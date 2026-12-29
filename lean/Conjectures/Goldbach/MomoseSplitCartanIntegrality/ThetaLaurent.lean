import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ThetaProducts
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.Normed.Group.Ultra

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.ThetaLaurent in the Goldbach archive (Apache-2.0).

section TateThetaUniqueness

-- Adapted from LANA-Project/tate-curves-theta, Theta/Uniqueness.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# The nonarchimedean `q`-difference uniqueness engine

For a Tate parameter `q` over a complete nonarchimedean field `K` (`0 < ‖q‖ < 1`), a
convergent two-sided Laurent series `f u = ∑' n : ℤ, aₙ · uⁿ` that is **`q`-invariant**
(`f (q · u) = f u` for all `u : Kˣ`) is necessarily **constant**. This is the analytic engine
behind three separate facts the project has repeatedly deferred as seams:

* the Jacobi triple product identity `theta = thetaProd` (`Theta/Product.lean`, #105): both
  sides obey `f (q·u) = (q·u)⁻¹ · f u`, so their ratio is `q`-invariant, hence constant;
* the *unconditional* zero divisor of the naive series `theta` (`Theta/Divisor.lean`, #88),
  currently stated conditionally on `theta = thetaProd`;
* membership `tatePoint_mem` (#116) and surjectivity of `Kˣ/qᶻ → E_q(K)` (#118): a
  `q`-invariant Laurent function with no poles is constant.

This file builds the shared engine **once**.

## The mathematical core (elementary, given coefficient uniqueness)

Write `f (q·u) = ∑' n, aₙ qⁿ uⁿ`. Comparing with `f u = ∑' n, aₙ uⁿ`, *uniqueness of Laurent
coefficients* forces `aₙ · qⁿ = aₙ`, i.e. `aₙ · (qⁿ − 1) = 0`, for every `n`. Since `q` is not
a root of unity (`qⁿ ≠ 1` for `n ≠ 0`, `TateParameter.zpow_ne_one`), `qⁿ − 1 ≠ 0` for `n ≠ 0`,
so `aₙ = 0` for `n ≠ 0` and `f` collapses to its constant term `a₀`.

The only nonelementary input is the **Laurent coefficient uniqueness principle**
`LaurentCoeffUnique`: over a complete nonarchimedean field, a convergent two-sided Laurent
series is determined by its values on `Kˣ`. This is the nonarchimedean analogue of the identity
theorem for Laurent expansions (its proof is a Newton-polygon / ultrametric maximum-modulus
argument that is not yet in this tree); the engine below is proved **conditionally** on it,
proved without placeholders, taking it as an explicit hypothesis. Everything else — the reduction of
`q`-invariance to the coefficient relation and the collapse to `a₀` — is elementary and proved
here in full, so the recurring project seam is reduced to this single named principle.

## Main definitions

* `TateCurvesTheta.LaurentCoeffUnique` : the coefficient-uniqueness principle for convergent
  two-sided Laurent series over `K`.

## Main results

* `TateCurvesTheta.TateParameter.zpow_ne_one` : `qⁿ ≠ 1` for `n ≠ 0` (integer exponents).
* `TateCurvesTheta.TateParameter.tsum_eq_coeff_zero_of_qinv` : a Laurent series whose
  coefficients satisfy `aₙ · qⁿ = aₙ` sums to its constant term `a₀` (the collapse step).
* `TateCurvesTheta.TateParameter.const_of_qinvariant_laurent` : **the engine** — given
  `LaurentCoeffUnique`, a `q`-invariant convergent Laurent series equals its constant term
  `a₀` at every `u`.
* `TateCurvesTheta.TateParameter.thetaDiv_q_smul` : the ratio `theta / thetaProd` is
  `q`-invariant (its automorphy factors `(q·u)⁻¹` cancel), the precise hypothesis to which the
  engine applies to close `theta = thetaProd`.

## Closing `theta = thetaProd` (the remaining seams)

With the engine in hand, `theta = thetaProd` follows once two further inputs are supplied:

1. `LaurentCoeffUnique K` — the coefficient-uniqueness principle above;
2. a **Laurent representation of the ratio** `theta u / thetaProd u = ∑' n, cₙ uⁿ` (division of
   two convergent products), the one genuinely analytic step flagged in `Theta/Product.lean`.

Given both, `thetaDiv_q_smul` makes the ratio `q`-invariant, `const_of_qinvariant_laurent`
makes it the constant `c₀`, and matching the leading term pins `c₀ = 1`. Steps 1–2 and the
`c₀ = 1` normalization are left as precisely-stated seams; the reusable engine and the ratio's
`q`-invariance are delivered here in full.

## References

* J. Tate, *A review of non-Archimedean elliptic functions*.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, §10.4 (Jacobi triple product via the
  functional-equation uniqueness argument).
* S. Mochizuki, *The Étale Theta Function*, §1, Proposition 1.4.
-/

open Filter Topology

namespace TateCurvesTheta

/-- The **Laurent coefficient uniqueness principle** over `K`: a convergent two-sided Laurent
series is determined by its values on `Kˣ`. If two coefficient families `a, b : ℤ → K` give
summable Laurent series with `∑' n, aₙ uⁿ = ∑' n, bₙ uⁿ` for every `u : Kˣ`, then `a = b`.

This is the nonarchimedean identity theorem for Laurent expansions. Its proof (a Newton-polygon
/ ultrametric maximum-modulus argument) is not yet in this tree; it is the single analytic input
to the `q`-difference engine below and is carried as an explicit hypothesis rather than
left as placeholders. -/
def LaurentCoeffUnique (K : Type*) [NormedField K] : Prop :=
  ∀ a b : ℤ → K,
    (∀ u : Kˣ, Summable fun n : ℤ => a n * (u : K) ^ n) →
    (∀ u : Kˣ, Summable fun n : ℤ => b n * (u : K) ^ n) →
    (∀ u : Kˣ, (∑' n : ℤ, a n * (u : K) ^ n) = ∑' n : ℤ, b n * (u : K) ^ n) →
    a = b

namespace TateParameter

variable {K : Type*} [NormedField K]
variable (t : TateParameter K)

/-- **A Tate parameter is not a root of unity (integer exponents).** For `n ≠ 0`, `qⁿ ≠ 1`.
This extends `TateParameter.pow_ne_one` (natural exponents) to all of `ℤ`, and is the
nonvanishing `qⁿ − 1 ≠ 0` that drives the `q`-difference engine. -/
lemma zpow_ne_one {n : ℤ} (hn : n ≠ 0) : (t.q : K) ^ n ≠ 1 := by
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · intro h
    have h' : (t.q : K) ^ (-n) = 1 := by
      rw [zpow_neg, h, inv_one]
    have hnat : (t.q : K) ^ (-n).toNat = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -n)]; exact h'
    exact t.pow_ne_one (by omega : 0 < (-n).toNat) hnat
  · intro h
    have hnat : (t.q : K) ^ n.toNat = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hpos.le]; exact h
    exact t.pow_ne_one (by omega : 0 < n.toNat) hnat

/-- **Collapse of a `q`-invariant Laurent series to its constant term.** If the coefficients
satisfy the shift relation `aₙ · qⁿ = aₙ` for every `n`, then `aₙ = 0` for `n ≠ 0`
(`qⁿ − 1 ≠ 0` by `zpow_ne_one`) and the two-sided sum reduces to `a₀`. No convergence
hypothesis is needed: the family is supported at `0`. -/
theorem tsum_eq_coeff_zero_of_qinv (a : ℤ → K) (hcoeff : ∀ n : ℤ, a n * (t.q : K) ^ n = a n)
    (u : Kˣ) : (∑' n : ℤ, a n * (u : K) ^ n) = a 0 := by
  have haz : ∀ n : ℤ, n ≠ 0 → a n = 0 := by
    intro n hn
    have h1 : a n * ((t.q : K) ^ n - 1) = 0 := by
      rw [mul_sub, mul_one, hcoeff n, sub_self]
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) (t.zpow_ne_one hn)
  rw [tsum_eq_single (0 : ℤ) fun n hn => by rw [haz n hn, zero_mul], zpow_zero, mul_one]

/-- **The `q`-difference uniqueness engine.** Given the Laurent coefficient uniqueness principle
`LaurentCoeffUnique K`, a convergent two-sided Laurent series `f u = ∑' n, aₙ uⁿ` that is
`q`-invariant (`hqinv`: `∑' n, aₙ (q·u)ⁿ = ∑' n, aₙ uⁿ` for all `u`) equals its constant term
`a₀` at every `u : Kˣ`.

The proof reindexes `f (q·u) = ∑' n, (aₙ qⁿ) uⁿ`; uniqueness forces `aₙ qⁿ = aₙ`, and
`tsum_eq_coeff_zero_of_qinv` collapses the sum to `a₀`. -/
theorem const_of_qinvariant_laurent (huniq : LaurentCoeffUnique K) (a : ℤ → K)
    (hsum : ∀ u : Kˣ, Summable fun n : ℤ => a n * (u : K) ^ n)
    (hqinv : ∀ u : Kˣ,
      (∑' n : ℤ, a n * ((t.q : K) * (u : K)) ^ n) = ∑' n : ℤ, a n * (u : K) ^ n) :
    ∀ u : Kˣ, (∑' n : ℤ, a n * (u : K) ^ n) = a 0 := by
  -- Termwise reindexing `aₙ (q·v)ⁿ = (aₙ qⁿ) vⁿ`.
  have hpt : ∀ (v : Kˣ) (n : ℤ),
      a n * ((t.q : K) * (v : K)) ^ n = (a n * (t.q : K) ^ n) * (v : K) ^ n := by
    intro v n; rw [mul_zpow]; ring
  -- The shifted coefficient family `n ↦ aₙ qⁿ` is summable (it is `f` evaluated at `q·v`).
  have hbsum : ∀ v : Kˣ, Summable fun n : ℤ => (a n * (t.q : K) ^ n) * (v : K) ^ n := by
    intro v
    refine (hsum (t.q * v)).congr fun n => ?_
    rw [Units.val_mul, hpt v n]
  -- `q`-invariance in coefficient form: the shifted family has the same sums as `a`.
  have heq : ∀ v : Kˣ,
      (∑' n : ℤ, (a n * (t.q : K) ^ n) * (v : K) ^ n) = ∑' n : ℤ, a n * (v : K) ^ n := by
    intro v
    rw [tsum_congr fun n => (hpt v n).symm]
    exact hqinv v
  -- Coefficient uniqueness pins the shift relation `aₙ qⁿ = aₙ`.
  have hcoeff : (fun n : ℤ => a n * (t.q : K) ^ n) = a := huniq _ a hbsum hsum heq
  exact t.tsum_eq_coeff_zero_of_qinv a fun n => congrFun hcoeff n

/-- **The ratio `theta / thetaProd` is `q`-invariant.** Both `theta` and `thetaProd` transform
under `u ↦ q·u` by the *same* automorphy factor `(q·u)⁻¹` (`theta_q_smul`,
`thetaProd_q_smul`), so it cancels in the quotient:
`theta (q·u) · thetaProd (q·u)⁻¹ = theta u · thetaProd u⁻¹`.

This is the precise `q`-invariance hypothesis fed to `const_of_qinvariant_laurent` (once the
ratio is exhibited as a convergent Laurent series) to force `theta = thetaProd`. -/
theorem thetaDiv_q_smul [CompleteSpace K] (u : Kˣ) :
    t.theta (t.q * u) * (t.thetaProd (t.q * u))⁻¹ = t.theta u * (t.thetaProd u)⁻¹ := by
  have wne : (t.q : K) * (u : K) ≠ 0 := mul_ne_zero t.q.ne_zero u.ne_zero
  -- Inverting the `thetaProd` automorphy turns the factor `(q·u)⁻¹` into `(q·u)`.
  have h2 : (t.thetaProd (t.q * u))⁻¹ = ((t.q : K) * (u : K)) * (t.thetaProd u)⁻¹ := by
    rw [thetaProd_q_smul, mul_inv, inv_inv]
  rw [theta_q_smul, h2, mul_mul_mul_comm, inv_mul_cancel₀ wne, one_mul]

end TateParameter

end TateCurvesTheta

end TateThetaUniqueness

section TateThetaThetaProdLaurent

-- Adapted from LANA-Project/tate-curves-theta, Theta/ThetaProdLaurent.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# `theta = thetaProd` from a global Laurent expansion of `thetaProd` (a cleaner reduction)

For a Tate parameter `q` over a complete nonarchimedean field `K` (`0 < ‖q‖ < 1`), the naive
`q`-theta series `theta` (`Theta/Basic.lean`) and the product form `thetaProd`
(`Theta/Product.lean`) both satisfy the *same* automorphy relation
`f (q·u) = (q·u)⁻¹ · f u` (`theta_q_smul`, `thetaProd_q_smul`). The **Jacobi triple product
identity** asserts they coincide: `theta t u = thetaProd t u`.

This file gives a reduction of that identity to a **single, clean analytic seam**: that
`thetaProd` is a *global* two-sided Laurent series,
```
TateParameter.ThetaProdLaurentRepr t :
  ∃ b : ℤ → K, (∀ u, Summable (n ↦ bₙ uⁿ)) ∧ (∀ u, thetaProd u = ∑' n, bₙ uⁿ).
```
It is deliberately a strict simplification of the earlier `RatioLaurentRepr` seam of
`Theta/TripleProduct.lean` (#124/#142):

* it is a statement about `thetaProd` **alone** — no division by `thetaProd`, no ratio;
* it carries **no** bundled `q`-invariance clause. Where `RatioLaurentRepr` had to *assume* the
  `q`-invariance of the ratio's coefficients (deriving it on all of `Kˣ` needs a
  density/continuity argument across the zero locus `-qᶻ`), here the corresponding recursion on
  the coefficients of `thetaProd` is **derived** below, purely from the automorphy relation
  `thetaProd_q_smul` and coefficient uniqueness.

## The mathematical core (elementary, given the seam and coefficient uniqueness)

Write `thetaProd u = ∑' n, bₙ uⁿ`. Feeding `u ↦ q·u` and comparing with the automorphy relation
`thetaProd (q·u) = (q·u)⁻¹ · thetaProd u`:
```
∑' n, (bₙ qⁿ) uⁿ  =  thetaProd (q·u)  =  (q·u)⁻¹ · thetaProd u  =  ∑' n, (bₙ₊₁ q⁻¹) uⁿ,
```
the right-hand reindexing being `∑' n, bₙ (q·u)⁻¹ uⁿ = ∑' n, bₙ q⁻¹ uⁿ⁻¹ = ∑' n, bₙ₊₁ q⁻¹ uⁿ`.
*Laurent coefficient uniqueness* (`LaurentCoeffUnique`) forces `bₙ qⁿ = bₙ₊₁ q⁻¹`, i.e. the
recursion `bₙ₊₁ = qⁿ⁺¹ bₙ`. Its unique solution is `bₙ = b₀ · q^(e n)` with `e n = n(n+1)/2`
the triangular exponent of `theta` (`thetaExp`), because `e (n+1) - e n = n+1`. Hence
```
thetaProd u = ∑' n, b₀ · q^(e n) · uⁿ = b₀ · theta u   for every u : Kˣ,
```
and a single normalization value `theta u₀ = thetaProd u₀ ≠ 0` pins `b₀ = 1`, giving
`theta = thetaProd`.

## Why the summability obligation is trivial here (and where the real difficulty now lives)

The `RatioLaurentRepr` route requires the ratio's Laurent coefficients to be summable on **all**
of `Kˣ` (clause (a) of `RatioLaurentRepr`). That clause is genuinely obstructed: the honest
`ratio = theta / thetaProd` coefficients obtained from the annulus reciprocal
(`Theta/RatioAnnulus.lean`) do *not* have norms tending to `0` as `n → -∞` (a nonarchimedean
sup-of-norms bound on the three-fold Cauchy product leaves a norm-`≤ 1` contribution from the
low-order term), so global summability of that family cannot come from norm estimates — its true
decay *is* the triple product identity. This reduction sidesteps that obstruction: the honest
coefficients of `thetaProd` are `bₙ = q^(e n)`, whose family is *already* known to be summable
(`thetaTerm_summable`). The **only** residual content of `ThetaProdLaurentRepr` is therefore the
*factorization* — that the infinite product `thetaProd` admits a global Laurent development at
all, i.e. is a rigid-analytic function on the annulus `Kˣ`. That is the correct, minimal target
for closing `theta = thetaProd` (its natural home is a nonarchimedean “analytic-on-an-annulus
functions have a global Laurent expansion” principle, not yet in this tree).

## Main definitions

* `TateCurvesTheta.TateParameter.ThetaProdLaurentRepr` : the clean seam — `thetaProd` is a global
  two-sided Laurent series.

## Main results

* `TateParameter.thetaExp_succ` : `e (n+1) = e n + (n+1)` for the triangular exponent.
* `TateParameter.thetaProd_eq_const_mul_theta` : given `LaurentCoeffUnique K` and
  `ThetaProdLaurentRepr t`, there is a constant `b₀` with `thetaProd u = b₀ · theta u` for all `u`.
* `TateParameter.theta_eq_thetaProd_of_thetaProdLaurent` : with, in addition, one normalization
  value, `theta = thetaProd`.
* `TateParameter.theta_eq_zero_iff_of_thetaProdLaurent` : the resulting unconditional-on-the-seam
  series-theta divisor.

## References

* J. Tate, *A review of non-Archimedean elliptic functions*.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, §10.4 (Jacobi triple product via the
  functional-equation uniqueness argument).
* S. Mochizuki, *The Étale Theta Function*, §1, Proposition 1.4.
-/

namespace TateCurvesTheta

/-- The triangular exponent satisfies `e (n+1) = e n + (n+1)`; equivalently the coefficients of
`theta`, `q^(e n)`, obey the same `q`-difference recursion as any global Laurent expansion of a
function with `theta`'s automorphy factor. -/
lemma thetaExp_succ (n : ℤ) : thetaExp (n + 1) = thetaExp n + (n + 1) := by
  have h1 : 2 * thetaExp (n + 1) = 2 * thetaExp n + 2 * (n + 1) := by
    rw [two_mul_thetaExp, two_mul_thetaExp]; ring
  omega

namespace TateParameter

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (t : TateParameter K)

/-- **The clean analytic seam for the triple product identity.** The product form `thetaProd`
is a convergent two-sided Laurent series: there is a coefficient family `b : ℤ → K`, summable on
all of `Kˣ`, with `thetaProd u = ∑' n, bₙ uⁿ` for every `u`.

Unlike `RatioLaurentRepr` (`Theta/TripleProduct.lean`) this is a statement about `thetaProd`
alone and carries no `q`-invariance clause: the required recursion on the `bₙ` is *derived* from
`thetaProd_q_smul` in `thetaProd_eq_const_mul_theta`. -/
def ThetaProdLaurentRepr : Prop :=
  ∃ b : ℤ → K,
    (∀ u : Kˣ, Summable fun n : ℤ => b n * (u : K) ^ n) ∧
    (∀ u : Kˣ, t.thetaProd u = ∑' n : ℤ, b n * (u : K) ^ n)

omit [IsUltrametricDist K] in
/-- **`thetaProd` is a constant multiple of `theta`.** Given the Laurent coefficient uniqueness
principle `LaurentCoeffUnique K` and a global Laurent expansion of `thetaProd`
(`ThetaProdLaurentRepr t`), the automorphy relation `thetaProd_q_smul` forces the recursion
`bₙ₊₁ = qⁿ⁺¹ bₙ` on the coefficients (via coefficient uniqueness), whose unique solution
`bₙ = b₀ · q^(e n)` matches the coefficients of `theta`. Hence `thetaProd u = b₀ · theta u` for
every `u : Kˣ`. -/
theorem thetaProd_eq_const_mul_theta (huniq : LaurentCoeffUnique K)
    (hrepr : t.ThetaProdLaurentRepr) :
    ∃ b₀ : K, ∀ u : Kˣ, t.thetaProd u = b₀ * t.theta u := by
  obtain ⟨b, hsum, hfact⟩ := hrepr
  have hqne : (t.q : K) ≠ 0 := t.q.ne_zero
  -- The two coefficient families whose Laurent series both compute `thetaProd (q·u)`:
  -- `A n = bₙ qⁿ` (from `∑ bₙ (q·u)ⁿ`) and `B n = bₙ₊₁ q⁻¹` (from `(q·u)⁻¹ ∑ bₙ uⁿ`).
  -- Summability of `A`.
  have hAsum : ∀ v : Kˣ, Summable fun n : ℤ => (b n * (t.q : K) ^ n) * (v : K) ^ n := by
    intro v
    refine (hsum (t.q * v)).congr fun n => ?_
    rw [Units.val_mul, mul_zpow]; ring
  -- Summability of `B`: reindex the summable family `n ↦ bₙ vⁿ` by the shift `n ↦ n + 1`.
  have hBsum : ∀ v : Kˣ, Summable fun n : ℤ => (b (n + 1) * (t.q : K)⁻¹) * (v : K) ^ n := by
    intro v
    have h1 : Summable fun n : ℤ => b (n + 1) * (v : K) ^ (n + 1) :=
      (hsum v).comp_injective (i := fun n : ℤ => n + 1) fun a c h => by simpa using h
    have h2 : Summable fun n : ℤ => b (n + 1) * (v : K) ^ n := by
      refine (h1.mul_right (v : K)⁻¹).congr fun n => ?_
      rw [mul_assoc, zpow_add_one₀ v.ne_zero, mul_assoc, mul_inv_cancel₀ v.ne_zero, mul_one]
    refine (h2.mul_left (t.q : K)⁻¹).congr fun n => ?_
    ring
  -- The `A`-series computes `thetaProd (q·v)`.
  have hAeq : ∀ v : Kˣ,
      (∑' n : ℤ, (b n * (t.q : K) ^ n) * (v : K) ^ n) = t.thetaProd (t.q * v) := by
    intro v
    rw [hfact (t.q * v)]
    refine tsum_congr fun n => ?_
    rw [Units.val_mul, mul_zpow]; ring
  -- Reindexing lemma: `∑' n, bₙ₊₁ vⁿ = v⁻¹ · thetaProd v`.
  have hshift : ∀ v : Kˣ,
      (∑' n : ℤ, b (n + 1) * (v : K) ^ n) = (v : K)⁻¹ * t.thetaProd v := by
    intro v
    have key : (∑' n : ℤ, b (n + 1) * (v : K) ^ n)
        = ∑' m : ℤ, b m * (v : K) ^ m * (v : K)⁻¹ := by
      rw [← Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) fun m => b m * (v : K) ^ m * (v : K)⁻¹]
      refine tsum_congr fun n => ?_
      simp only [Equiv.coe_addRight]
      rw [mul_assoc]
      congr 1
      rw [zpow_add_one₀ v.ne_zero, mul_assoc, mul_inv_cancel₀ v.ne_zero, mul_one]
    rw [key, tsum_mul_right, ← hfact v, mul_comm]
  -- The `B`-series also computes `thetaProd (q·v)`.
  have hBeq : ∀ v : Kˣ,
      (∑' n : ℤ, (b (n + 1) * (t.q : K)⁻¹) * (v : K) ^ n) = t.thetaProd (t.q * v) := by
    intro v
    have hpull : (∑' n : ℤ, (b (n + 1) * (t.q : K)⁻¹) * (v : K) ^ n)
        = (t.q : K)⁻¹ * ∑' n : ℤ, b (n + 1) * (v : K) ^ n := by
      rw [← tsum_mul_left]; exact tsum_congr fun n => by ring
    rw [hpull, hshift v, thetaProd_q_smul, mul_inv]; ring
  -- Coefficient uniqueness: `bₙ qⁿ = bₙ₊₁ q⁻¹`.
  have hAB : (fun n : ℤ => b n * (t.q : K) ^ n) = fun n : ℤ => b (n + 1) * (t.q : K)⁻¹ :=
    huniq _ _ hAsum hBsum fun v => by rw [hAeq v, hBeq v]
  -- Hence the recursion `bₙ₊₁ = qⁿ⁺¹ bₙ`.
  have hrec : ∀ n : ℤ, b (n + 1) = (t.q : K) ^ (n + 1) * b n := by
    intro n
    have hABn : b n * (t.q : K) ^ n = b (n + 1) * (t.q : K)⁻¹ := congrFun hAB n
    calc b (n + 1)
        = b (n + 1) * (t.q : K)⁻¹ * (t.q : K) := by
          rw [mul_assoc, inv_mul_cancel₀ hqne, mul_one]
      _ = b n * (t.q : K) ^ n * (t.q : K) := by rw [← hABn]
      _ = b n * ((t.q : K) ^ n * (t.q : K)) := by ring
      _ = b n * (t.q : K) ^ (n + 1) := by rw [← zpow_add_one₀ hqne]
      _ = (t.q : K) ^ (n + 1) * b n := by ring
  -- Solve the recursion: `bₙ = b₀ · q^(e n)` (matching `theta`'s coefficients).
  have hclosed : ∀ n : ℤ, b n = b 0 * (t.q : K) ^ thetaExp n := by
    intro n
    induction n using Int.induction_on with
    | zero => simp [thetaExp]
    | succ i ih =>
        have hts : thetaExp ((i : ℤ) + 1) = thetaExp (i : ℤ) + ((i : ℤ) + 1) :=
          thetaExp_succ (i : ℤ)
        rw [hrec (i : ℤ), ih, hts, zpow_add₀ hqne (thetaExp (i : ℤ)) ((i : ℤ) + 1)]; ring
    | pred i ih =>
        -- From `hrec (-i-1)` : `b(-i) = q^(-i) · b(-i-1)`, solve for `b(-i-1)`.
        have hr : b (-(i : ℤ)) = (t.q : K) ^ (-(i : ℤ)) * b (-(i : ℤ) - 1) := by
          have h := hrec (-(i : ℤ) - 1); simpa using h
        have hstep : b (-(i : ℤ) - 1) = (t.q : K) ^ (i : ℤ) * b (-(i : ℤ)) := by
          rw [hr, ← mul_assoc, ← zpow_add₀ hqne]; simp
        have hts : thetaExp (-(i : ℤ) - 1) = thetaExp (-(i : ℤ)) + (i : ℤ) := by
          have h := thetaExp_succ (-(i : ℤ) - 1); simp only [sub_add_cancel] at h; omega
        rw [hstep, ih, hts, zpow_add₀ hqne (thetaExp (-(i : ℤ))) (i : ℤ)]; ring
  -- Conclude: `thetaProd u = ∑ b₀ q^(e n) uⁿ = b₀ · theta u`.
  refine ⟨b 0, fun u => ?_⟩
  rw [hfact u, theta_apply, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [hclosed n]; ring

omit [IsUltrametricDist K] in
/-- **The Jacobi triple product identity `theta = thetaProd`, from the clean seam.** Beyond the
coefficient-uniqueness principle and the global Laurent expansion of `thetaProd`, all that is
needed is one normalization value: a point `u₀` with `theta u₀ ≠ 0` and `theta u₀ = thetaProd u₀`.
This pins the constant `b₀` of `thetaProd_eq_const_mul_theta` to `1`. -/
theorem theta_eq_thetaProd_of_thetaProdLaurent (huniq : LaurentCoeffUnique K)
    (hrepr : t.ThetaProdLaurentRepr) {u₀ : Kˣ} (hu₀ : t.theta u₀ ≠ 0)
    (hnorm : t.theta u₀ = t.thetaProd u₀) (u : Kˣ) :
    t.theta u = t.thetaProd u := by
  obtain ⟨b₀, hb₀⟩ := t.thetaProd_eq_const_mul_theta huniq hrepr
  -- Normalize: `theta u₀ = thetaProd u₀ = b₀ · theta u₀`, so `theta u₀ ≠ 0` gives `b₀ = 1`.
  have hb1 : b₀ = 1 := by
    have h := hb₀ u₀
    rw [← hnorm] at h
    have h' : (b₀ - 1) * t.theta u₀ = 0 := by ring_nf; linear_combination -h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact sub_eq_zero.mp h''
    · exact absurd h'' hu₀
  rw [hb₀ u, hb1, one_mul]

omit [IsUltrametricDist K] in
/-- **The zero divisor of the naive series `theta`, from the clean seam.** Given the
coefficient-uniqueness principle, the global Laurent expansion of `thetaProd`, and the single
normalization value, the series `theta` vanishes exactly on the `qᶻ`-orbit of `-1`. This
discharges the conditionality of `theta_eq_zero_iff_of_eq_thetaProd` (`Theta/Divisor.lean`, #88)
via the `ThetaProdLaurentRepr` seam. -/
theorem theta_eq_zero_iff_of_thetaProdLaurent (huniq : LaurentCoeffUnique K)
    (hrepr : t.ThetaProdLaurentRepr) {u₀ : Kˣ} (hu₀ : t.theta u₀ ≠ 0)
    (hnorm : t.theta u₀ = t.thetaProd u₀) (u : Kˣ) :
    t.theta u = 0 ↔ ∃ k : ℤ, (u : K) = -(t.q : K) ^ k :=
  t.theta_eq_zero_iff_of_eq_thetaProd u
    (t.theta_eq_thetaProd_of_thetaProdLaurent huniq hrepr hu₀ hnorm u)

end TateParameter

end TateCurvesTheta

end TateThetaThetaProdLaurent

section TateThetaThetaProdGlobalLaurent

-- Adapted from LANA-Project/tate-curves-theta, Theta/ThetaProdGlobalLaurent.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# `thetaProd` is a global two-sided Laurent series (the rigid-analytic core of `theta = thetaProd`)

For a Tate parameter `q` over a complete nonarchimedean field `K` (`0 < ‖q‖ < 1`), the product form
`thetaProd` (`Theta/Product.lean`) factors through the elementary factor `thetaProdFactor`:
```
thetaProd u = thetaProdFactor(-q) · thetaProdFactor(q·u) · thetaProdFactor(u⁻¹).
```
The Euler `q`-binomial expansion (`Theta/FactorSeries.lean`) develops each `thetaProdFactor` as a
convergent power series `thetaProdFactor c = ∑' k, E k · cᵏ`, with **super-geometrically decaying**
coefficients `‖E k‖ = ‖q‖^{k(k-1)/2}`. Consequently:

* `A(u) := thetaProdFactor(q·u) = ∑' k, (E k qᵏ) uᵏ` is an everywhere-convergent power series
  in `u`;
* `B(u) := thetaProdFactor(u⁻¹) = ∑' k, E k u⁻ᵏ` is an everywhere-convergent power series in
  `u⁻¹`.

Their product is a *global* two-sided Laurent series: writing the coefficient families as
`ℤ`-indexed families supported on `ℕ` and `-ℕ` respectively, the nonarchimedean Cauchy product
(`HasSum.mul_of_nonarchimedean`, `Mathlib/Topology/Algebra/InfiniteSum/Nonarchimedean.lean`)
followed by a shear reindexing `(n, m) ↦ (n + m, m)` on `ℤ × ℤ` and a fibrewise sum
(`HasSum.prod_fiberwise`) yields coefficients
```
bₗ = thetaProdFactor(-q) · ∑' m, aLaurentCoeff(ℓ - m) · bLaurentCoeff(m)
```
with `∀ u, Summable (ℓ ↦ bₗ uˡ)` and `∀ u, thetaProd u = ∑' ℓ, bₗ uˡ`. This is exactly the seam
`TateParameter.ThetaProdLaurentRepr` (`Theta/ThetaProdLaurent.lean`).

The point is that *no norm estimate on the Laurent coefficients is needed*: global convergence is
inherited from the two everywhere-convergent one-sided series through the ultrametric Cauchy
product, sidestepping the obstruction diagnosed for the `RatioLaurentRepr` route (whose honest
coefficients do not decay as `n → -∞`). This discharges the rigid-analytic core of the Jacobi
triple product identity.

## Main results

* `TateParameter.hasSum_laurentConvolution` : the reusable nonarchimedean Cauchy product of a power
  series in `u` and a power series in `u⁻¹` as a global two-sided Laurent series (the same shape is
  what the Weierstrass-defect development of #146 reduces to).
* `TateParameter.thetaProdLaurentRepr` : `thetaProd` admits a global two-sided Laurent expansion,
  i.e. the seam `ThetaProdLaurentRepr t` holds unconditionally.
* `TateParameter.thetaProd_eq_const_mul_theta_of_laurentCoeffUnique` : consequently, given only the
  Laurent coefficient uniqueness principle `LaurentCoeffUnique K`, there is a constant `b₀` with
  `thetaProd u = b₀ · theta u` for every `u`.
* `TateParameter.theta_eq_thetaProd_of_laurentCoeffUnique` : with, in addition, one normalization
  value `theta u₀ = thetaProd u₀ ≠ 0`, the Jacobi triple product identity `theta = thetaProd`. All
  rigid-analytic content is now discharged; the sole remaining obligation is the scalar
  normalization `b₀ = 1`.

## References

* J. Tate, *A review of non-Archimedean elliptic functions*.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, §10.4 (Jacobi triple product).
* A. Robert, *A Course in p-adic Analysis*, §6 (convergent Laurent series on annuli).
-/

open scoped Topology

namespace TateCurvesTheta

namespace TateParameter

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (t : TateParameter K)

/-- A ultrametric normed field is a nonarchimedean ring: the open balls at `0` are additive
subgroups, so every neighbourhood of `0` contains an open additive subgroup. This equips `K` with
the ultrametric Cauchy product `HasSum.mul_of_nonarchimedean`. -/
instance (priority := 100) instNonarchimedeanRingOfUltrametric : NonarchimedeanRing K where
  toIsTopologicalRing := inferInstance
  is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean

/-- The `ℤ`-indexed coefficient family of `A(u) = thetaProdFactor(q·u)`, supported on `n ≥ 0`,
where the coefficient of `uⁿ` is the Euler `q`-binomial coefficient `E n` times `qⁿ`. -/
noncomputable def aLaurentCoeff (n : ℤ) : K :=
  if 0 ≤ n then factorCoeff t n.toNat * (t.q : K) ^ n.toNat else 0

/-- The `ℤ`-indexed coefficient family of `B(u) = thetaProdFactor(u⁻¹)`, supported on `m ≤ 0`,
where the coefficient of `uᵐ` is the Euler `q`-binomial coefficient `E (-m)`. -/
noncomputable def bLaurentCoeff (m : ℤ) : K :=
  if m ≤ 0 then factorCoeff t (-m).toNat else 0

omit [CompleteSpace K] [IsUltrametricDist K] in
@[simp] lemma aLaurentCoeff_natCast (k : ℕ) :
    t.aLaurentCoeff k = factorCoeff t k * (t.q : K) ^ k := by
  simp [aLaurentCoeff]

omit [CompleteSpace K] [IsUltrametricDist K] in
@[simp] lemma bLaurentCoeff_negNatCast (k : ℕ) :
    t.bLaurentCoeff (-(k : ℤ)) = factorCoeff t k := by
  simp [bLaurentCoeff]

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- `aLaurentCoeff` vanishes on negative indices. -/
lemma aLaurentCoeff_of_neg {n : ℤ} (hn : n < 0) : t.aLaurentCoeff n = 0 := by
  simp [aLaurentCoeff, not_le.mpr hn]

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- `bLaurentCoeff` vanishes on positive indices. -/
lemma bLaurentCoeff_of_pos {m : ℤ} (hm : 0 < m) : t.bLaurentCoeff m = 0 := by
  simp [bLaurentCoeff, not_le.mpr hm]

/-- The coefficient family of `A` is summable (the power series `A` converges everywhere). -/
lemma summable_aLaurentCoeff : Summable t.aLaurentCoeff := by
  rw [← (Nat.cast_injective (R := ℤ)).summable_iff (f := t.aLaurentCoeff) (fun n hn => ?_)]
  · exact (t.factorCoeff_summable (t.q : K)).congr fun k => by simp
  · rw [Set.mem_range] at hn
    have hneg : n < 0 := by
      by_contra h
      exact hn ⟨n.toNat, by simp [Int.toNat_of_nonneg (not_lt.mp h)]⟩
    exact t.aLaurentCoeff_of_neg hneg

/-- The coefficient family of `B` is summable (the power series `B` converges everywhere). -/
lemma summable_bLaurentCoeff : Summable t.bLaurentCoeff := by
  have hinj : Function.Injective (fun k : ℕ => -(k : ℤ)) := fun a b h => by simpa using h
  rw [← hinj.summable_iff (f := t.bLaurentCoeff) (fun m hm => ?_)]
  · exact (t.factorCoeff_summable (1 : K)).congr fun k => by simp
  · rw [Set.mem_range] at hm
    have hpos : 0 < m := by
      by_contra h
      exact hm ⟨(-m).toNat, by simp [Int.toNat_of_nonneg (neg_nonneg.mpr (not_lt.mp h))]⟩
    exact t.bLaurentCoeff_of_pos hpos

/-- `A(u) = thetaProdFactor(q·u)` as a two-sided Laurent series with coefficients
`aLaurentCoeff`. -/
lemma aLaurentCoeff_hasSum (u : Kˣ) :
    HasSum (fun n : ℤ => t.aLaurentCoeff n * (u : K) ^ n)
      (t.thetaProdFactor ((t.q : K) * (u : K))) := by
  have hnat : HasSum (fun k : ℕ => factorCoeff t k * ((t.q : K) * (u : K)) ^ k)
      (t.thetaProdFactor ((t.q : K) * (u : K))) := by
    rw [thetaProdFactor_eq_tsum]; exact (t.factorCoeff_summable _).hasSum
  have hoff : ∀ n : ℤ, n ∉ Set.range ((↑) : ℕ → ℤ) →
      t.aLaurentCoeff n * (u : K) ^ n = 0 := by
    intro n hn
    rw [Set.mem_range] at hn
    have hneg : n < 0 := by
      by_contra h
      exact hn ⟨n.toNat, by simp [Int.toNat_of_nonneg (not_lt.mp h)]⟩
    simp [t.aLaurentCoeff_of_neg hneg]
  have hcomp : ((fun n : ℤ => t.aLaurentCoeff n * (u : K) ^ n) ∘ ((↑) : ℕ → ℤ))
      = fun k : ℕ => factorCoeff t k * ((t.q : K) * (u : K)) ^ k := by
    funext k
    simp only [Function.comp_apply, aLaurentCoeff_natCast, zpow_natCast, mul_pow]
    ring
  rw [← (Nat.cast_injective (R := ℤ)).hasSum_iff
      (f := fun n : ℤ => t.aLaurentCoeff n * (u : K) ^ n) hoff, hcomp]
  exact hnat

/-- `B(u) = thetaProdFactor(u⁻¹)` as a two-sided Laurent series with coefficients
`bLaurentCoeff`. -/
lemma bLaurentCoeff_hasSum (u : Kˣ) :
    HasSum (fun m : ℤ => t.bLaurentCoeff m * (u : K) ^ m)
      (t.thetaProdFactor ((u : K)⁻¹)) := by
  have hnat : HasSum (fun k : ℕ => factorCoeff t k * ((u : K)⁻¹) ^ k)
      (t.thetaProdFactor ((u : K)⁻¹)) := by
    rw [thetaProdFactor_eq_tsum]; exact (t.factorCoeff_summable _).hasSum
  have hinj : Function.Injective (fun k : ℕ => -(k : ℤ)) := fun a b h => by simpa using h
  have hoff : ∀ m : ℤ, m ∉ Set.range (fun k : ℕ => -(k : ℤ)) →
      t.bLaurentCoeff m * (u : K) ^ m = 0 := by
    intro m hm
    rw [Set.mem_range] at hm
    have hpos : 0 < m := by
      by_contra h
      exact hm ⟨(-m).toNat, by simp [Int.toNat_of_nonneg (neg_nonneg.mpr (not_lt.mp h))]⟩
    simp [t.bLaurentCoeff_of_pos hpos]
  have hcomp : ((fun m : ℤ => t.bLaurentCoeff m * (u : K) ^ m) ∘ (fun k : ℕ => -(k : ℤ)))
      = fun k : ℕ => factorCoeff t k * ((u : K)⁻¹) ^ k := by
    funext k
    simp only [Function.comp_apply, bLaurentCoeff_negNatCast, zpow_neg, zpow_natCast, inv_pow]
  rw [← hinj.hasSum_iff (f := fun m : ℤ => t.bLaurentCoeff m * (u : K) ^ m) hoff, hcomp]
  exact hnat

/-- The global two-sided Laurent coefficients of `thetaProd`: the constant `thetaProdFactor(-q)`
times the nonarchimedean convolution of the `A`- and `B`-coefficient families. -/
noncomputable def thetaProdLaurentCoeff (ℓ : ℤ) : K :=
  t.thetaProdFactor (-(t.q : K)) *
    ∑' m : ℤ, t.aLaurentCoeff (ℓ - m) * t.bLaurentCoeff m

/-- **Nonarchimedean Cauchy product of a power series and a reverse power series.** Over a complete
nonarchimedean field, if `∑' n, αₙ uⁿ = A` and `∑' m, βₘ uᵐ = B` are two convergent two-sided
series (typically `α` supported on `ℕ` and `β` on `-ℕ`, i.e. a power series in `u` and one in
`u⁻¹`), then their product is the convergent Laurent series with convolution coefficients
`ℓ ↦ ∑' m, α(ℓ - m)·βₘ`. The proof is the ultrametric Cauchy product `HasSum.mul_of_nonarchimedean`
reindexed by the shear `(n, m) ↦ (n + m, m)` on `ℤ × ℤ`, summed over the fibres `n + m = ℓ`;
no norm estimate on the resulting coefficients is required. -/
lemma hasSum_laurentConvolution {α β : ℤ → K} {A B : K} (u : Kˣ)
    (hA : HasSum (fun n : ℤ => α n * (u : K) ^ n) A)
    (hB : HasSum (fun m : ℤ => β m * (u : K) ^ m) B) :
    HasSum (fun ℓ : ℤ => (∑' m : ℤ, α (ℓ - m) * β m) * (u : K) ^ ℓ) (A * B) := by
  have hAB := hA.mul_of_nonarchimedean hB
  -- Shear `(ℓ, m) ↦ (ℓ - m, m)` on `ℤ × ℤ`, so the new first coordinate is `n + m`.
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hshear : HasSum
      (fun p : ℤ × ℤ => (α (p.1 - p.2) * (u : K) ^ (p.1 - p.2)) * (β p.2 * (u : K) ^ p.2))
      (A * B) :=
    (e.hasSum_iff (f := fun p : ℤ × ℤ =>
      (α p.1 * (u : K) ^ p.1) * (β p.2 * (u : K) ^ p.2))).mpr hAB
  refine hshear.prod_fiberwise (fun ℓ => ?_)
  -- The `ℓ`-fibre, after collapsing `u^{ℓ-m}·u^m = u^ℓ`.
  have hfun : (fun m : ℤ => (α (ℓ - m) * (u : K) ^ (ℓ - m)) * (β m * (u : K) ^ m))
      = fun m : ℤ => (α (ℓ - m) * β m) * (u : K) ^ ℓ := by
    funext m
    have hexp : ℓ - m + m = ℓ := by ring
    rw [mul_mul_mul_comm, ← zpow_add₀ u.ne_zero, hexp]
  -- Fibrewise summability, obtained by slicing the (summable) sheared product family.
  have hslice : Summable (fun m : ℤ =>
      (α (ℓ - m) * (u : K) ^ (ℓ - m)) * (β m * (u : K) ^ m)) := by
    have hinj : Function.Injective (fun m : ℤ => ((ℓ, m) : ℤ × ℤ)) :=
      fun a b h => by simpa using congrArg Prod.snd h
    simpa only [Function.comp_def] using hshear.summable.comp_injective hinj
  have hconv : Summable (fun m : ℤ => α (ℓ - m) * β m) := by
    refine ((hfun ▸ hslice).mul_right ((u : K) ^ ℓ)⁻¹).congr fun m => ?_
    rw [mul_assoc, mul_inv_cancel₀ (zpow_ne_zero ℓ u.ne_zero), mul_one]
  have hfiber := hconv.hasSum.mul_right ((u : K) ^ ℓ)
  rwa [← hfun] at hfiber

/-- **`thetaProd` develops as a global two-sided Laurent series.** For every unit `u`,
`thetaProd u = ∑' ℓ, thetaProdLaurentCoeff ℓ · uˡ`, and the family is summable. This is the
nonarchimedean Cauchy product of the everywhere-convergent power series
`A(u) = thetaProdFactor(q·u)` and `B(u) = thetaProdFactor(u⁻¹)`, restored by the constant factor
`thetaProdFactor(-q)`. -/
lemma thetaProd_hasSum_laurent (u : Kˣ) :
    HasSum (fun ℓ : ℤ => t.thetaProdLaurentCoeff ℓ * (u : K) ^ ℓ) (t.thetaProd u) := by
  have h := hasSum_laurentConvolution u (t.aLaurentCoeff_hasSum u) (t.bLaurentCoeff_hasSum u)
  have hval : t.thetaProdFactor (-(t.q : K)) *
      (t.thetaProdFactor ((t.q : K) * (u : K)) * t.thetaProdFactor ((u : K)⁻¹))
      = t.thetaProd u := by
    rw [thetaProd_apply]; ring
  have hfinal := h.mul_left (t.thetaProdFactor (-(t.q : K)))
  rw [hval] at hfinal
  have hcoeffun : (fun ℓ : ℤ => t.thetaProdLaurentCoeff ℓ * (u : K) ^ ℓ)
      = fun ℓ : ℤ => t.thetaProdFactor (-(t.q : K)) *
          ((∑' m : ℤ, t.aLaurentCoeff (ℓ - m) * t.bLaurentCoeff m) * (u : K) ^ ℓ) := by
    funext ℓ; rw [thetaProdLaurentCoeff]; ring
  rw [hcoeffun]
  exact hfinal

/-- **The rigid-analytic core of `theta = thetaProd`.** The product form `thetaProd` admits a
global two-sided Laurent expansion; equivalently, the seam `ThetaProdLaurentRepr t`
(`Theta/ThetaProdLaurent.lean`) holds unconditionally over any complete nonarchimedean field. -/
theorem thetaProdLaurentRepr : t.ThetaProdLaurentRepr :=
  ⟨t.thetaProdLaurentCoeff,
    fun u => (t.thetaProd_hasSum_laurent u).summable,
    fun u => (t.thetaProd_hasSum_laurent u).tsum_eq.symm⟩

/-- **`thetaProd` is a constant multiple of `theta`, unconditionally in the Laurent expansion.**
Combining the global Laurent expansion `thetaProdLaurentRepr` with the Laurent coefficient
uniqueness principle `LaurentCoeffUnique K`, there is a constant `b₀` with
`thetaProd u = b₀ · theta u` for every `u`. The only remaining input for the full Jacobi triple
product `theta = thetaProd` is the scalar normalization `b₀ = 1` (equivalently, one `u₀` with
`theta u₀ = thetaProd u₀ ≠ 0`). -/
theorem thetaProd_eq_const_mul_theta_of_laurentCoeffUnique (huniq : LaurentCoeffUnique K) :
    ∃ b₀ : K, ∀ u : Kˣ, t.thetaProd u = b₀ * t.theta u :=
  t.thetaProd_eq_const_mul_theta huniq t.thetaProdLaurentRepr

/-- **The Jacobi triple product identity `theta = thetaProd`, given only `LaurentCoeffUnique` and
one normalization value.** With the global Laurent expansion of `thetaProd` now unconditional
(`thetaProdLaurentRepr`), all rigid-analytic content is discharged: the identity `theta = thetaProd`
follows from the Laurent coefficient uniqueness principle together with a single point `u₀` where
`theta u₀ = thetaProd u₀ ≠ 0` (which pins the constant `b₀` of
`thetaProd_eq_const_mul_theta_of_laurentCoeffUnique` to `1`). This is the wiring of
`theta_eq_thetaProd_of_thetaProdLaurent` through the unconditional seam. -/
theorem theta_eq_thetaProd_of_laurentCoeffUnique (huniq : LaurentCoeffUnique K) {u₀ : Kˣ}
    (hu₀ : t.theta u₀ ≠ 0) (hnorm : t.theta u₀ = t.thetaProd u₀) (u : Kˣ) :
    t.theta u = t.thetaProd u :=
  t.theta_eq_thetaProd_of_thetaProdLaurent huniq t.thetaProdLaurentRepr hu₀ hnorm u

end TateParameter

end TateCurvesTheta

end TateThetaThetaProdGlobalLaurent

section TateThetaLaurentSphere

-- Adapted from LANA-Project/tate-curves-theta, Theta/LaurentSphere.lean.
-- Goldbach migration f1816511176f779e0f96740f20b65637471d078e. Rebased imports and edited documentation.
/-
Copyright (c) 2026 The tate-curves-theta contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The tate-curves-theta contributors
-/

/-!
# Reducing nonarchimedean Laurent coefficient uniqueness to finiteness of zeros on a sphere

The `q`-difference engine in `Theta/Uniqueness.lean` (#119) is proved conditionally on the
`LaurentCoeffUnique K` principle: over a complete nonarchimedean field, a convergent two-sided
Laurent series `∑' n : ℤ, cₙ uⁿ` is determined by its values on `Kˣ`. That principle is the
nonarchimedean identity theorem for Laurent expansions.

A *sibling* reduction (`Theta/LaurentUnique.lean`, #121) reduces `LaurentCoeffUnique` to
`LaurentStrictDom`: the existence, for a nonzero family, of a radius at which one term
**strictly** dominates. That seam is unfortunately **false for discretely-valued fields** such
as `ℚₚ`: the family `cₙ = qⁿ⁽ⁿ⁻¹⁾ᐟ²` is nonzero and summable on every `u : Kˣ`, yet at every
radius `‖u‖ = ‖q‖ᵂ` (all radii, since the value group is `‖q‖ℤ`) the maximal term norm is
attained by *two* adjacent indices `n = −w` and `n = −w + 1` — a Newton polygon whose edge
slopes exhaust `ℤ`. So no strictly dominant term exists, and `LaurentStrictDom (ℚₚ)` cannot be
discharged for the project's abstract `K` (which is realized by `ℚₚ`).

This file installs the **correct** residual seam, the one that survives the discrete case:

> **`LaurentSphereZerosFinite K`** — a nonzero coefficient family `c : ℤ → K` whose Laurent
> series is summable on all of `Kˣ` has, on each sphere `{u : Kˣ | ‖u‖ = ρ}`, only **finitely
> many** zeros of `u ↦ ∑' n, cₙ uⁿ`.

This is exactly the Strassmann / Newton-polygon *finiteness of zeros* input (Robert §6.2): a
nonzero convergent (Laurent) series has finitely many roots on each sphere. Unlike
`LaurentStrictDom`, it is *true* for `ℚₚ`, so discharging it makes the whole `q`-difference
engine — and downstream `theta = thetaProd` (#105/#88), `tatePoint_mem` route 1 (#116) and
surjectivity (#118) — unconditional.

The reduction proved here is elementary and unconditional: if a nonzero family vanished on **all**
of `Kˣ`, it would in particular vanish at the infinitely many *distinct* norm-one units
`1 + qᵏ⁺¹` (`k : ℕ`) — each has norm exactly `1` by the ultrametric isosceles law and they are
pairwise distinct because `‖q‖ᵏ⁺¹` is strictly antitone — contradicting finiteness of the zeros
on the unit sphere. Feeding `LaurentSphereZerosFinite` gives `LaurentCoeffUnique`.

## Main definitions

* `TateCurvesTheta.LaurentSphereZerosFinite` : the finiteness-of-zeros-per-sphere seam (the
  Strassmann input), the honest residual obligation for coefficient uniqueness.

## Main results

* `TateCurvesTheta.TateParameter.norm_one_add_qpow` : `‖1 + qᵏ⁺¹‖ = 1`.
* `TateCurvesTheta.TateParameter.sphereWitness` : the norm-one units `1 + qᵏ⁺¹`, and
  `sphereWitness_injective` : they are pairwise distinct.
* `TateCurvesTheta.TateParameter.laurentCoeffUnique_of_sphereZerosFinite` :
  `LaurentSphereZerosFinite K → LaurentCoeffUnique K`.
* `TateCurvesTheta.TateParameter.const_of_qinvariant_laurent_of_sphereZerosFinite` : the #119
  engine with its `LaurentCoeffUnique` hypothesis replaced by `LaurentSphereZerosFinite`.

## The residual seam

`LaurentSphereZerosFinite K` is *not* proved here: it is Strassmann's theorem for the sphere,
absent from Mathlib (no Newton-polygon / Weierstrass-preparation machinery over nonarchimedean
fields as of 2026-07). It is stated precisely so a follow-up can discharge it — via the ultrametric
Newton polygon of `c` restricted to a sphere — and thereby settle `LaurentCoeffUnique` for the
project's `K`, including the discrete case `ℚₚ` that `LaurentStrictDom` cannot reach.

## References

* J. Tate, *A review of non-Archimedean elliptic functions*.
* A. Robert, *A Course in p-adic Analysis*, §6.1–6.2 (the maximum term; Strassmann's theorem;
  finiteness of zeros of a convergent series).
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, §IV (Newton polygons).
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Ch. V, Thm 3.1.
-/

open Filter Topology

namespace TateCurvesTheta

variable {K : Type*} [NormedField K]

/-- **Finiteness of zeros on a sphere** — the Strassmann residual seam for Laurent coefficient
uniqueness. For every coefficient family `c : ℤ → K` giving a summable Laurent series on all of
`Kˣ` and not identically zero, and every radius `ρ : ℝ`, the set of units `u` with `‖u‖ = ρ` at
which the series vanishes is finite.

This is the nonarchimedean *finiteness of zeros* fact (Newton polygon / Strassmann): a nonzero
convergent series has only finitely many roots on each sphere. In contrast to
`LaurentStrictDom`, it holds for discretely-valued `K` such as `ℚₚ`. -/
def LaurentSphereZerosFinite (K : Type*) [NormedField K] : Prop :=
  ∀ c : ℤ → K, c ≠ 0 →
    (∀ u : Kˣ, Summable fun n : ℤ => c n * (u : K) ^ n) →
    ∀ ρ : ℝ, {u : Kˣ | ‖(u : K)‖ = ρ ∧ (∑' n : ℤ, c n * (u : K) ^ n) = 0}.Finite

namespace TateParameter

variable [IsUltrametricDist K] (t : TateParameter K)

/-- **The norm-one units `1 + qᵏ⁺¹`.** Since `‖qᵏ⁺¹‖ = ‖q‖ᵏ⁺¹ < 1 = ‖1‖`, the ultrametric
isosceles law forces `‖1 + qᵏ⁺¹‖ = max ‖1‖ ‖qᵏ⁺¹‖ = 1`. -/
lemma norm_one_add_qpow (k : ℕ) : ‖(1 : K) + (t.q : K) ^ (k + 1)‖ = 1 := by
  have hlt : ‖(t.q : K) ^ (k + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) t.norm_lt_one (Nat.succ_ne_zero k)
  have hne : ‖(1 : K)‖ ≠ ‖(t.q : K) ^ (k + 1)‖ := by
    rw [norm_one]; exact ne_of_gt hlt
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one, max_eq_left hlt.le]

/-- The elements `1 + qᵏ⁺¹` are nonzero (their norm is `1`), hence lie in `Kˣ`. -/
lemma one_add_qpow_ne_zero (k : ℕ) : (1 : K) + (t.q : K) ^ (k + 1) ≠ 0 := by
  intro h
  have := t.norm_one_add_qpow k
  rw [h, norm_zero] at this
  exact one_ne_zero this.symm

/-- The norm-one unit `1 + qᵏ⁺¹` as an element of `Kˣ`. -/
noncomputable def sphereWitness (k : ℕ) : Kˣ :=
  Units.mk0 ((1 : K) + (t.q : K) ^ (k + 1)) (t.one_add_qpow_ne_zero k)

@[simp] lemma sphereWitness_val (k : ℕ) :
    (t.sphereWitness k : K) = (1 : K) + (t.q : K) ^ (k + 1) := rfl

/-- The witnesses `1 + qᵏ⁺¹` are pairwise distinct: their `q`-parts `qᵏ⁺¹` have distinct norms
`‖q‖ᵏ⁺¹` (strictly antitone since `0 < ‖q‖ < 1`), so `pow_right_injective₀` separates the
exponents. -/
lemma sphereWitness_injective : Function.Injective t.sphereWitness := by
  intro j k h
  have hv : (1 : K) + (t.q : K) ^ (j + 1) = (1 : K) + (t.q : K) ^ (k + 1) := by
    have := congrArg (Units.val) h
    simpa only [sphereWitness_val] using this
  have hq : (t.q : K) ^ (j + 1) = (t.q : K) ^ (k + 1) := add_left_cancel hv
  have hnorm : ‖(t.q : K)‖ ^ (j + 1) = ‖(t.q : K)‖ ^ (k + 1) := by
    rw [← norm_pow, ← norm_pow, hq]
  have := pow_right_injective₀ t.norm_q_pos (ne_of_lt t.norm_lt_one) hnorm
  omega

/-- **Reduction of `LaurentCoeffUnique` to `LaurentSphereZerosFinite`.** By linearity (apply to
the difference `c := a - b`) coefficient uniqueness is equivalent to: a summable Laurent family
that vanishes identically on `Kˣ` is the zero family. If such a family `c` were nonzero, then by
`LaurentSphereZerosFinite` its zeros on the unit sphere `{u | ‖u‖ = 1}` are finite; but the
infinitely many distinct norm-one units `1 + qᵏ⁺¹` (`k : ℕ`, `sphereWitness`) are all zeros of
the series, a contradiction. Hence `c = 0`, i.e. `a = b`. -/
theorem laurentCoeffUnique_of_sphereZerosFinite (t : TateParameter K)
    (hfin : LaurentSphereZerosFinite K) : LaurentCoeffUnique K := by
  intro a b hsa hsb heq
  by_contra hab
  -- `c := a - b` is a nonzero coefficient family whose Laurent series vanishes on all of `Kˣ`.
  have hcne : (a - b) ≠ 0 := sub_ne_zero.mpr hab
  have hcsum : ∀ u : Kˣ, Summable fun n : ℤ => (a - b) n * (u : K) ^ n := by
    intro u
    refine ((hsa u).sub (hsb u)).congr fun n => ?_
    rw [Pi.sub_apply, sub_mul]
  have hczero : ∀ u : Kˣ, (∑' n : ℤ, (a - b) n * (u : K) ^ n) = 0 := by
    intro u
    have hsplit : (∑' n : ℤ, (a - b) n * (u : K) ^ n)
        = (∑' n : ℤ, a n * (u : K) ^ n) - ∑' n : ℤ, b n * (u : K) ^ n := by
      rw [← (hsa u).tsum_sub (hsb u)]
      exact tsum_congr fun n => by rw [Pi.sub_apply, sub_mul]
    rw [hsplit, heq u, sub_self]
  -- The zeros on the unit sphere are finite …
  have hZfin := hfin (a - b) hcne hcsum 1
  -- … yet each `sphereWitness k` is such a zero, and they are pairwise distinct.
  have hmem : ∀ k : ℕ, t.sphereWitness k ∈
      {u : Kˣ | ‖(u : K)‖ = 1 ∧ (∑' n : ℤ, (a - b) n * (u : K) ^ n) = 0} := by
    intro k
    exact ⟨by rw [sphereWitness_val]; exact t.norm_one_add_qpow k, hczero _⟩
  exact (Set.infinite_of_injective_forall_mem t.sphereWitness_injective hmem) hZfin

/-- **The `q`-difference engine under the Strassmann seam.** The #119 engine
`const_of_qinvariant_laurent`, with its `LaurentCoeffUnique` hypothesis replaced by
`LaurentSphereZerosFinite`: a `q`-invariant convergent Laurent series equals its constant term
`a₀` at every `u : Kˣ`. Unlike the `LaurentStrictDom` variant, the seam consumed here is not
vacuous for discretely-valued `K`. -/
theorem const_of_qinvariant_laurent_of_sphereZerosFinite (hfin : LaurentSphereZerosFinite K)
    (a : ℤ → K) (hsum : ∀ u : Kˣ, Summable fun n : ℤ => a n * (u : K) ^ n)
    (hqinv : ∀ u : Kˣ,
      (∑' n : ℤ, a n * ((t.q : K) * (u : K)) ^ n) = ∑' n : ℤ, a n * (u : K) ^ n) :
    ∀ u : Kˣ, (∑' n : ℤ, a n * (u : K) ^ n) = a 0 :=
  t.const_of_qinvariant_laurent (t.laurentCoeffUnique_of_sphereZerosFinite hfin) a hsum hqinv

end TateParameter

end TateCurvesTheta

end TateThetaLaurentSphere
