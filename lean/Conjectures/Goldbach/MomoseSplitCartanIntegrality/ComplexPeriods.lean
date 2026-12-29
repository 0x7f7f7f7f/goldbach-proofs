import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M032

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.ComplexPeriods in the Goldbach archive (Apache-2.0).

section ComplexP

/- Adapted from Conjectures.PaperProblems.SerreTorsionUniform.S04WeierstrassP (Apache-2.0),
CGandGameEngineLearner/goldbach-proofs at c5da554a9fe50e81035c99b22e0c75c63a87eb54.
Only the earlier MerelAllDimensions prerequisites used here are retained. -/

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Elliptic/WeierstrassP.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Filter Topology Bornology

namespace PeriodPair

variable (L : PeriodPair) {z w : ℂ}

theorem analyticAt_weierstrassP (hz : z ∉ L.lattice) : AnalyticAt ℂ ℘[L] z :=
  L.analyticOnNhd_weierstrassP z hz

theorem analyticAt_derivWeierstrassP (hz : z ∉ L.lattice) : AnalyticAt ℂ ℘'[L] z :=
  L.analyticOnNhd_derivWeierstrassP z hz

theorem weierstrassP_eq_of_sub_mem (h : z - w ∈ L.lattice) : ℘[L] z = ℘[L] w := by
  simpa using L.weierstrassP_add_coe w ⟨z - w, h⟩

theorem tendsto_weierstrassP (hz : z ∈ L.lattice) : Tendsto ℘[L] (𝓝[≠] z) (cobounded ℂ) :=
  tendsto_cobounded_of_meromorphicOrderAt_neg ((L.order_weierstrassP z hz).trans_lt (by decide))

theorem isConnected_notMem_lattice (L' : PeriodPair) (z w : ℂ) :
    IsConnected {t | z + t ∉ L.lattice ∧ w + t ∉ L'.lattice} := by
  have countable (L : PeriodPair) (z : ℂ) : {t | z + t ∈ L.lattice}.Countable :=
    L.latticeEquivProd.injective.countable.to_set.preimage (add_right_injective z)
  simpa using! ((countable L z).union (countable L' w)).isConnected_compl_of_one_lt_rank (by simp)

open Classical in

theorem exists_weierstrassP_eq (x : ℂ) : ∃ z ∉ L.lattice, ℘[L] z = x := by

  by_contra! hx
  let f (z : ℂ) := if z ∈ L.lattice then 0 else (℘[L] z - x)⁻¹
  have entire : Differentiable ℂ f := fun z ↦ by

    have agrees : (fun u ↦ (℘[L] u - x)⁻¹) =ᶠ[𝓝[≠] z] f := by
      filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds z),
        self_mem_nhdsWithin] with u isolated ne using (ite_eq_right fun hu ↦ isolated ⟨hu, ne⟩).symm
    have limit : Tendsto (fun u ↦ (℘[L] u - x)⁻¹) (𝓝[≠] z) (𝓝 (f z)) := by
      unfold f
      split_ifs with hz
      · exact tendsto_inv₀_cobounded.comp
          ((tendsto_sub_const_cobounded x).comp (L.tendsto_weierstrassP hz))
      · exact (((L.analyticAt_weierstrassP hz).continuousAt.tendsto.sub_const x).inv₀
          (sub_ne_zero.2 (hx z hz))).mono_left nhdsWithin_le_nhds
    exact ((MeromorphicAt.congr (by fun_prop) agrees).analyticAt
      (continuousAt_iff_punctured_nhds.2 (limit.congr' agrees))).differentiableAt
  have compact := IsZLattice.isCompact_range_of_periodic L.lattice f entire.continuous
    fun z l hl ↦ by simp [f, L.lattice.add_mem_iff_left hl, L.weierstrassP_add_coe z ⟨l, hl⟩]
  have half := L.ω₁_div_two_notMem_lattice
  simpa [f, half, sub_eq_zero, hx _ half] using
    entire.apply_eq_apply_of_bounded compact.isBounded (L.ω₁ / 2) 0

theorem hasDerivAt_weierstrassP (hz : z ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] z) z :=
  L.deriv_weierstrassP ▸ (L.analyticAt_weierstrassP hz).differentiableAt.hasDerivAt

theorem hasDerivAt_derivWeierstrassP (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by

  have product (u) (hu : u ∉ L.lattice) : ℘'[L] u *
      (deriv ℘'[L] u - (6 * ℘[L] u ^ 2 - L.g₂ / 2)) = 0 := by
    have cubic : (℘'[L] · ^ 2) =ᶠ[𝓝 u] fun v ↦ 4 * ℘[L] v ^ 3 - L.g₂ * ℘[L] v - L.g₃ :=
      mem_of_superset (L.isClosed_lattice.isOpen_compl.mem_nhds hu) L.derivWeierstrassP_sq
    have dh := (L.analyticAt_weierstrassP hu).differentiableAt
    have dh' := (L.analyticAt_derivWeierstrassP hu).differentiableAt
    have derivative := cubic.deriv_eq
    simp (disch := fun_prop (disch := assumption)) at derivative
    linear_combination derivative / 2

  obtain zero | zero := L.analyticOnNhd_derivWeierstrassP.eq_zero_or_eq_zero_of_mul_eq_zero
    (fun u hu ↦ by
      have hp := L.analyticAt_weierstrassP (z := u) hu
      have hq := L.analyticAt_derivWeierstrassP (z := u) hu
      fun_prop (disch := assumption)) product
    (by simpa using! (L.isConnected_notMem_lattice L 0 0).2)
  · have root (x) : 4 * x ^ 3 - L.g₂ * x - L.g₃ = 0 := by
      obtain ⟨u, hu, rfl⟩ := L.exists_weierstrassP_eq x
      simp [← L.derivWeierstrassP_sq u hu, zero u hu]
    grind [root 0, root 1, root 2]
  · exact (L.analyticAt_derivWeierstrassP hz).differentiableAt.hasDerivAt.congr_deriv
      (sub_eq_zero.1 (zero z hz))

variable {c : ℂ} (hc : c ≠ 0)
include hc

theorem exists_mul_mem_iff : ∃ L' : PeriodPair, ∀ z, c * z ∈ L'.lattice ↔ z ∈ L.lattice := by
  refine ⟨⟨c * L.ω₁, c * L.ω₂, LinearIndependent.pair_iff.2 fun s t h => ?_⟩, fun z => ?_⟩
  · exact LinearIndependent.pair_iff.1 L.indep s t <|
      mul_left_cancel₀ hc (by simpa [mul_add, mul_left_comm] using h)
  · simp only [mem_lattice, mul_left_comm _ c, ← mul_add, mul_right_inj' hc]

variable {L} {L' : PeriodPair} (h : ∀ z, c * z ∈ L'.lattice ↔ z ∈ L.lattice)
include h

theorem tsum_lattice_eq_of_mul_mem_iff (f : ℂ → ℂ) :
    ∑' l : L'.lattice, f l = ∑' l : L.lattice, f (c * l) :=
  let e : L.lattice ≃ L'.lattice := (Equiv.mulLeft₀ c hc).subtypeEquiv fun z => (h z).symm
  (e.tsum_eq fun l => f l).symm

theorem G_eq_div_of_mul_mem_iff (n : ℕ) : L'.G n = L.G n / c ^ n := by
  rw [G, G, tsum_lattice_eq_of_mul_mem_iff hc h fun l => (l ^ n)⁻¹, ← tsum_div_const]
  exact tsum_congr fun l => by ring

theorem weierstrassP_mul (z : ℂ) : ℘[L'] (c * z) = ℘[L] z / c ^ 2 := by
  rw [weierstrassP, weierstrassP, ← tsum_div_const,
    tsum_lattice_eq_of_mul_mem_iff hc h fun l => 1 / (c * z - l) ^ 2 - 1 / l ^ 2]
  exact tsum_congr fun l => by field_simp

end PeriodPair

end ComplexP

section CMPeriodSum

/-!
A distribution formula for the Weierstrass function. We reindex the
convergent difference series, without ever summing the two divergent
series of inverse squares separately. With Mathlib's value zero at
periods this also gives the identity at every point of the kernel.
-/

open PeriodPair
open scoped Classical
noncomputable section
namespace CMPeriod

variable {G : Type} [AddCommGroup G] {Λ : PeriodPair} {α : ℂ} {φ : ℂ →+ G}

/-- Multiplication by a complex number preserving the lattice descends. -/
theorem exists_mul (surj : Function.Surjective φ)
    (per : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    (stable : ∀ z ∈ Λ.lattice, α * z ∈ Λ.lattice) :
    ∃ U : G →+ G, ∀ z : ℂ, U (φ z) = φ (α * z) := by
  let f : ℂ →+ G := .mk' (fun z => φ (α * z)) (by
    intro z w
    rw [mul_add, map_add])
  have hk : φ.ker ≤ f.ker := by
    intro z hz
    exact AddMonoidHom.mem_ker.mpr ((per _).mpr (stable z ((per z).mp hz)))
  let b : {g : ℂ →+ G // φ.ker ≤ g.ker} := ⟨f, hk⟩
  exact ⟨φ.liftOfSurjective surj b, φ.liftOfRightInverse_comp_apply
    (Function.surjInv surj) (Function.rightInverse_surjInv surj) b⟩

/-- The two periods divided by n generate all points killed by n. -/
theorem finite_torsion (surj : Function.Surjective φ)
    (per : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice) {n : ℕ} (hn : 0 < n) :
    {P : G | n • P = 0}.Finite := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have finite (w : ℂ) (hw : w ∈ Λ.lattice) :
      (AddSubgroup.zmultiples (φ (w / n)) : Set G).Finite := by
    have ht : n • φ (w / n) = 0 := by
      rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn']
      exact (per w).mpr hw
    have hfin := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ht⟩
    exact Set.finite_coe_iff.mp hfin.finite_zmultiples
  have f₁ := finite _ Λ.ω₁_mem_lattice
  have f₂ := finite _ Λ.ω₂_mem_lattice
  refine ((f₁.prod f₂).image (fun t : G × G => t.1 + t.2)).subset ?_
  intro P hP
  obtain ⟨z, rfl⟩ := surj P
  have hz : n • z ∈ Λ.lattice :=
    (per _).mp ((map_nsmul φ n z).trans hP)
  obtain ⟨i, j, hij⟩ := PeriodPair.mem_lattice.mp hz
  refine ⟨(i • φ (Λ.ω₁ / n), j • φ (Λ.ω₂ / n)),
    ⟨AddSubgroup.mem_zmultiples_iff.mpr ⟨i, rfl⟩,
      AddSubgroup.mem_zmultiples_iff.mpr ⟨j, rfl⟩⟩, ?_⟩
  change i • φ (Λ.ω₁ / n) + j • φ (Λ.ω₂ / n) = φ z
  rw [← map_zsmul, ← map_zsmul, ← map_add, zsmul_eq_mul, zsmul_eq_mul,
    ← mul_div_assoc, ← mul_div_assoc, ← add_div, hij, nsmul_eq_mul, mul_div_cancel_left₀ _ hn']

private theorem reindex (per : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice) (hα : α ≠ 0)
    (K : Finset G) (roots : ∀ z, φ z ∈ K ↔ α * z ∈ Λ.lattice)
    (w : K → ℂ) (hw : ∀ k : K, φ (w k) = k.val) :
    ∃ e : (K × Λ.lattice) ≃ Λ.lattice,
      ∀ (k : K) (l : Λ.lattice), (e (k, l)).val = α * (l.val - w k) := by
  let f : K × Λ.lattice → Λ.lattice := fun q =>
    ⟨α * (q.2.val - w q.1), (roots _).mp (by
      rw [map_sub, (per _).mpr q.2.property, zero_sub, hw]
      have hn : α * (-w q.1) ∈ Λ.lattice := by
        rw [mul_neg]
        exact Λ.lattice.neg_mem ((roots _).mp (by rw [hw]; exact q.1.property))
      simpa only [map_neg, hw] using (roots _).mpr hn)⟩
  have hinj : Function.Injective f := by
    rintro ⟨k, l⟩ ⟨k', l'⟩ he
    have hs : l.val - w k = l'.val - w k' := mul_left_cancel₀ hα (congrArg Subtype.val he)
    have hk := congrArg φ hs
    rw [map_sub, map_sub, (per _).mpr l.property, (per _).mpr l'.property,
      hw, hw, zero_sub, zero_sub] at hk
    have hkk : k = k' := Subtype.ext (neg_injective hk)
    subst k'
    exact Prod.ext rfl (Subtype.ext (sub_left_inj.mp hs))
  have hon : Function.Surjective f := by
    intro v
    let t := v.val / α
    have ht : α * t = v.val := mul_div_cancel₀ _ hα
    let k : K := ⟨φ (-t), (roots _).mpr (by
      rw [mul_neg, ht]
      exact Λ.lattice.neg_mem v.property)⟩
    have hmem : t + w k ∈ Λ.lattice := by
      apply (per _).mp
      rw [map_add, hw]
      change φ t + φ (-t) = 0
      rw [map_neg, add_neg_cancel]
    refine ⟨(k, ⟨t + w k, hmem⟩), Subtype.ext ?_⟩
    change α * (t + w k - w k) = v.val
    rw [add_sub_cancel_right, ht]
  exact ⟨Equiv.ofBijective f ⟨hinj, hon⟩, fun _ _ => rfl⟩

private theorem scale_pole (hα : α ≠ 0) (x : ℂ) :
    α ^ 2 * (1 / (α * x) ^ 2) = 1 / x ^ 2 := by
  rw [mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hα)]

/-- Sum the differences over the preimages of the origin, using any representatives. -/
theorem wp_sum (per : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice) (hα : α ≠ 0)
    (K : Finset G) (roots : ∀ z, φ z ∈ K ↔ α * z ∈ Λ.lattice)
    (w : K → ℂ) (hw : ∀ k : K, φ (w k) = k.val) (z : ℂ) :
    ∑ k : K, (℘[Λ] (z + w k) - ℘[Λ] (w k)) = α ^ 2 * ℘[Λ] (α * z) := by
  obtain ⟨e, he⟩ := reindex per hα K roots w hw
  have hsum := (e.hasSum_iff.mpr (Λ.hasSum_weierstrassP (α * z))).mul_left (α ^ 2)
  refine (hasSum_fintype (fun k : K => ℘[Λ] (z + w k) - ℘[Λ] (w k))).unique ?_
  refine hsum.prod_fiberwise fun k => ?_
  refine ((Λ.hasSum_weierstrassP (z + w k)).sub (Λ.hasSum_weierstrassP (w k))).congr_fun ?_
  intro l
  change α ^ 2 * (1 / (α * z - (e (k, l)).val) ^ 2 - 1 / (e (k, l)).val ^ 2) =
    (1 / (z + w k - l.val) ^ 2 - 1 / l.val ^ 2) - (1 / (w k - l.val) ^ 2 - 1 / l.val ^ 2)
  rw [he, show α * z - α * (l.val - w k) = α * (z + w k - l.val) by ring,
    mul_sub, scale_pole hα, scale_pole hα, sub_sq_comm l.val (w k)]
  ring

/-- Transfer the analytic identity to a finite sum of translated coordinates. -/
theorem trace_formula (surj : Function.Surjective φ)
    (per : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice) (hα : α ≠ 0)
    (U : G →+ G) (act : ∀ z : ℂ, U (φ z) = φ (α * z))
    (K : Finset G) (mem : ∀ P, P ∈ K ↔ U P = 0)
    (x : G → ℂ) (a : ℂ) (hx : ∀ z, x (φ z) = ℘[Λ] z / a) (P : G) :
    ∑ Q ∈ K, (x (P + Q) - x Q) = α ^ 2 * x (U P) := by
  obtain ⟨z, rfl⟩ := surj P
  choose w hw using fun k : K => surj k.val
  have roots (t : ℂ) : φ t ∈ K ↔ α * t ∈ Λ.lattice := by rw [mem, act, per]
  rw [← K.sum_coe_sort, act, hx, ← mul_div_assoc,
    ← wp_sum per hα K roots w hw z, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [← hw k, ← map_add, hx, hx, sub_div]

end CMPeriod
end

end CMPeriodSum

section ComplexCurve

/- Adapted from Conjectures.PaperProblems.SerreTorsionUniform.S03Uniformization (Apache-2.0),
CGandGameEngineLearner/goldbach-proofs at c5da554a9fe50e81035c99b22e0c75c63a87eb54.
Only the earlier MerelAllDimensions prerequisites used here are retained. -/

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Elliptic/Uniformization.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open UpperHalfPlane ModularForm Real Filter Topology

namespace Modular

noncomputable def periodPair (τ : ℍ) : PeriodPair where
  ω₁ := τ
  ω₂ := 1
  indep := LinearIndependent.pair_iff.2 fun s t h => by
    have hs : s = 0 := by simpa [τ.im_pos.ne'] using congrArg Complex.im h
    simpa [hs] using h

theorem coe_latticeEquivProd_symm (τ : ℍ) (x : ℤ × ℤ) :
    ((periodPair τ).latticeEquivProd.symm x : ℂ) = x.1 * τ + x.2 :=
  ((periodPair τ).latticeEquiv_symm_apply x).trans (by simp [periodPair])

noncomputable def latticePoint (τ : ℍ) : (Fin 2 → ℤ) →+ ℂ :=
  .mk' (fun v => v 0 - v 1 * (τ : ℂ)) fun v w => by
    push_cast [Pi.add_apply]
    ring

@[simp] theorem latticePoint_apply (τ : ℍ) (v : Fin 2 → ℤ) :
    latticePoint τ v = v 0 - v 1 * (τ : ℂ) := rfl

theorem latticePoint_injective (τ : ℍ) : Function.Injective (latticePoint τ) := by
  refine (injective_iff_map_eq_zero _).2 fun v h => ?_
  have second : v 1 = 0 := by simpa [τ.im_pos.ne'] using congrArg Complex.im h
  simpa [funext_iff, second] using h

theorem mem_periodPair_lattice {τ : ℍ} {z : ℂ} :
    z ∈ (periodPair τ).lattice ↔ ∃ v, latticePoint τ v = z := by
  rw [PeriodPair.mem_lattice]
  exact ⟨fun ⟨m, n, h⟩ => ⟨![n, -m], by simpa [periodPair, add_comm] using h⟩,
    fun ⟨v, h⟩ => ⟨-v 1, v 0, by simpa [periodPair, neg_add_eq_sub] using h⟩⟩

theorem periodPair_G {k : ℕ} (hk : 3 ≤ k) (τ : ℍ) :
    (periodPair τ).G k = 2 * riemannZeta k * E hk τ := by
  let e := (finTwoArrowEquiv ℤ).trans (periodPair τ).latticeEquivProd.symm.toEquiv
  calc (periodPair τ).G k = ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand k v τ := by
        simp [PeriodPair.G, ← e.tsum_eq, e, coe_latticeEquivProd_symm, EisensteinSeries.eisSummand]
    _ = 2 * riemannZeta k * (1 / 2 * eisensteinSeries (N := 1) 0 k τ) := by
        rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk]
        ring

theorem riemannZeta_six : riemannZeta 6 = π ^ 6 / 945 := by
  have bernoulli_six : bernoulli 6 = 1 / 42 := by decide +kernel
  have euler := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  norm_num [bernoulli_six, Nat.factorial] at euler
  linear_combination euler

end Modular

namespace WeierstrassCurve

open PeriodPair

variable (W : WeierstrassCurve ℂ) (L : PeriodPair) {z w : ℂ}

def IsPeriodPair : Prop := L.g₂ = W.c₄ / 12 ∧ L.g₃ = W.c₆ / 216

noncomputable def uniformisingX (z : ℂ) : ℂ := ℘[L] z - W.b₂ / 12

noncomputable def uniformisingY (z : ℂ) : ℂ := (℘'[L] z - W.a₁ * W.uniformisingX L z - W.a₃) / 2

theorem exists_uniformisingX_eq (x : ℂ) : ∃ z ∉ L.lattice, W.uniformisingX L z = x := by
  simpa [uniformisingX, sub_eq_iff_eq_add] using L.exists_weierstrassP_eq (x + W.b₂ / 12)

theorem hasDerivAt_uniformisingX (hz : z ∉ L.lattice) : HasDerivAt (W.uniformisingX L)
    (2 * W.uniformisingY L z + W.a₁ * W.uniformisingX L z + W.a₃) z :=
  ((L.hasDerivAt_weierstrassP hz).sub_const _).congr_deriv (by grind [uniformisingY])

namespace IsPeriodPair

variable {W L} (h : W.IsPeriodPair L)
include h

theorem hasDerivAt_uniformisingY (hz : z ∉ L.lattice) : HasDerivAt (W.uniformisingY L)
    (3 * W.uniformisingX L z ^ 2 + 2 * W.a₂ * W.uniformisingX L z + W.a₄ -
      W.a₁ * W.uniformisingY L z) z := by
  have dx := (W.hasDerivAt_uniformisingX L hz).const_mul W.a₁
  refine ((((L.hasDerivAt_derivWeierstrassP hz).sub dx).sub_const _).div_const 2).congr_deriv ?_
  simp only [h.1, uniformisingX, c₄, b₂, b₄]
  ring

variable [W.IsElliptic]

theorem nonsingular (hz : z ∉ L.lattice) :
    W.toAffine.Nonsingular (W.uniformisingX L z) (W.uniformisingY L z) := by

  have cubic := L.derivWeierstrassP_sq z hz
  simp only [h.1, h.2, c₄, c₆, b₂, b₄, b₆] at cubic
  rw [← Affine.equation_iff_nonsingular, Affine.equation_iff, uniformisingY, uniformisingX, b₂]
  linear_combination cubic / 4

open Classical in

noncomputable def point (z : ℂ) : W.toAffine.Point :=
  if hz : z ∈ L.lattice then 0 else .some _ _ (h.nonsingular hz)

theorem point_of_notMem (hz : z ∉ L.lattice) : h.point z = .some _ _ (h.nonsingular hz) :=
  dite_eq_right hz

theorem point_eq_zero_iff : h.point z = 0 ↔ z ∈ L.lattice := by
  by_cases hz : z ∈ L.lattice <;> simp [point, hz, Affine.Point.some_ne_zero]

theorem point_add_of_mem (z : ℂ) (hw : w ∈ L.lattice) : h.point (z + w) = h.point z := by
  by_cases hz : z ∈ L.lattice <;> simp [point, hz, uniformisingX, uniformisingY,
    L.lattice.add_mem_iff_left hw, L.weierstrassP_add_coe z ⟨w, hw⟩,
    L.derivWeierstrassP_add_coe z ⟨w, hw⟩]

theorem point_surjective : Function.Surjective h.point := by
  rintro (_ | ⟨x, y, hxy⟩)
  · exact ⟨0, h.point_eq_zero_iff.2 (zero_mem _)⟩

  obtain ⟨z, hz, rfl⟩ := W.exists_uniformisingX_eq L x
  obtain rfl | rfl := Affine.Y_eq_of_X_eq hxy.1 (h.nonsingular hz).1 rfl
  · exact ⟨z, h.point_of_notMem hz⟩
  · use -z
    simp [point, hz, uniformisingX, uniformisingY]
    ring

theorem eventually_point_add_add_point_sub_eq {L' : PeriodPair} (h' : W.IsPeriodPair L')
    (hz : z ∉ L.lattice) (hw : w ∉ L'.lattice)
    (ne : W.uniformisingX L z ≠ W.uniformisingX L' w) :
    ∀ᶠ t in 𝓝 0, h.point (z + t) + h'.point (w - t) = h.point z + h'.point w := by

  let x₁ t := W.uniformisingX L (z + t)
  let y₁ t := W.uniformisingY L (z + t)
  let x₂ t := W.uniformisingX L' (w - t)
  let y₂ t := W.uniformisingY L' (w - t)
  let m t := (y₁ t - y₂ t) / (x₁ t - x₂ t)
  let x₃ t := W.toAffine.addX (x₁ t) (x₂ t) (m t)
  let y₃ t := W.toAffine.negAddY (x₁ t) (x₂ t) (y₁ t) (m t)
  have chord : ∀ᶠ t in 𝓝 0, z + t ∉ L.lattice ∧ w - t ∉ L'.lattice ∧ x₁ t - x₂ t ≠ 0 := by
    have off {L : PeriodPair} {f : ℂ → ℂ} (hf : Continuous f) (start : f 0 ∉ L.lattice) :
        ∀ᶠ t in 𝓝 0, f t ∉ L.lattice :=
      (L.isClosed_lattice.preimage hf).isOpen_compl.eventually_mem start
    have analytic : AnalyticAt ℂ (x₁ - x₂) 0 := by
      unfold x₁ x₂ uniformisingX
      have hp : AnalyticAt ℂ ℘[L] (z + 0) := L.analyticAt_weierstrassP (by simpa)
      have hq : AnalyticAt ℂ ℘[L'] (w - 0) := L'.analyticAt_weierstrassP (by simpa)
      fun_prop (disch := simpa)
    refine (off (by fun_prop) (by simpa)).and ((off (by fun_prop) (by simpa)).and ?_)
    exact analytic.continuousAt.eventually_ne (by simpa [x₁, x₂, sub_eq_zero])

  have velocity : ∀ᶠ t in 𝓝 0, HasDerivAt (fun t ↦ (x₃ t, y₃ t)) 0 t := by
    filter_upwards [chord] with t ⟨h₁, h₂, ne⟩
    have eq₁ := (Affine.equation_iff ..).1 (h.nonsingular h₁).1
    have eq₂ := (Affine.equation_iff ..).1 (h'.nonsingular h₂).1
    have dx₁ := (W.hasDerivAt_uniformisingX L h₁).comp_const_add
    have dy₁ := (h.hasDerivAt_uniformisingY h₁).comp_const_add
    have dx₂ := (W.hasDerivAt_uniformisingX L' h₂).comp_const_sub
    have dy₂ := (h'.hasDerivAt_uniformisingY h₂).comp_const_sub
    have dm : HasDerivAt m (x₁ t - x₂ t) t :=
      ((dy₁.fun_sub dy₂).fun_div (dx₁.fun_sub dx₂) ne).congr_deriv <|
        div_eq_of_eq_mul (pow_ne_zero 2 ne) (by linear_combination 2 * (eq₂ - eq₁))
    have dx₃ : HasDerivAt x₃ 0 t :=
      (((((dm.fun_pow 2).add (dm.const_mul _)).sub_const _).sub dx₁).sub dx₂).congr_deriv (by grind)
    have dy₃ : HasDerivAt y₃ 0 t := ((dm.fun_mul (dx₃.fun_sub dx₁)).add dy₁).congr_deriv <| by
      simp only [x₃, m, Affine.addX]
      field_simp
      linear_combination eq₂ - eq₁
    exact dx₃.prodMk dy₃

  filter_upwards [chord, Complex.eventually_eq_of_hasDerivAt_zero velocity]
    with t ⟨h₁, h₂, ne'⟩ (rest : (x₃ t, y₃ t) = (x₃ 0, y₃ 0))
  simp (disch := grind) only [point_of_notMem, Affine.Point.add_of_X_ne',
    Affine.slope_of_X_ne, neg_inj, Affine.Point.some.injEq]
  simpa [x₃, y₃, m, x₁, y₁, x₂, y₂] using rest

theorem point_add_sub_point_eq {L' : PeriodPair} (h' : W.IsPeriodPair L') {u v : ℂ}
    (hu : u ∉ L.lattice ∧ u + w ∉ L.lattice) (hv : v ∉ L'.lattice ∧ v + w ∉ L'.lattice) :
    h.point (u + w) - h.point u = h'.point (v + w) - h'.point v := by

  let f (t : ℂ) := h.point (u + t) - h'.point (v + t)
  have near (t) (ht : u + t ∉ L.lattice ∧ v + t ∉ L'.lattice) : ∀ᶠ t' in 𝓝 t, f t' = f t := by
    obtain ⟨x, hx⟩ :=
      Infinite.exists_notMem_finset {W.uniformisingX L (u + t), W.uniformisingX L' (v + t)}
    obtain ⟨z, hz, rfl⟩ := W.exists_uniformisingX_eq L x
    rw [← map_add_left_nhds_zero, eventually_map]
    filter_upwards [h.eventually_point_add_add_point_sub_eq h ht.1 hz (by grind),
      h'.eventually_point_add_add_point_sub_eq h ht.2 hz (by grind)] with s left right
    simp only [f, ← add_assoc]
    linear_combination (norm := abel) left - right

  have constant : f w = f 0 := eq_of_germ_isConstant_on (fun t ht ↦ ⟨f t, near t ht⟩)
    (L.isConnected_notMem_lattice L' u v).2 ⟨hu.2, hv.2⟩ (by simp [hu, hv])
  simpa [f, sub_eq_sub_iff_sub_eq_sub] using constant

theorem point_sub_of_ne (ne_zero : h.point z ≠ 0) (ne : h.point z ≠ h.point w) :
    h.point (z - w) = h.point z - h.point w := by
  by_cases hw : w ∈ L.lattice
  · simpa [h.point_eq_zero_iff.2 hw] using (h.point_add_of_mem (z - w) hw).symm

  obtain ⟨v, hv⟩ : ∃ v, h.point (v + (z - w)) = h.point z - h.point w :=
    h.point_surjective.comp (add_right_surjective (z - w)) _
  suffices mem : v ∈ L.lattice by rw [← hv, add_comm, h.point_add_of_mem _ mem]
  by_contra off
  have off' : v + (z - w) ∉ L.lattice := by rwa [← h.point_eq_zero_iff, hv, sub_eq_zero]
  have same : h.point (v + (z - w)) - h.point v = h.point (w + (z - w)) - h.point w :=
    h.point_add_sub_point_eq h ⟨off, off'⟩ ⟨hw, by simpa [← h.point_eq_zero_iff]⟩
  have zero : h.point v = 0 := by simpa [hv] using same
  exact off (h.point_eq_zero_iff.1 zero)

theorem point_add (z w : ℂ) : h.point (z + w) = h.point z + h.point w := by

  have : Infinite W.toAffine.Point := .of_surjective (·.xRep 0) fun x ↦ by
    obtain ⟨t, ht, rfl⟩ := W.exists_uniformisingX_eq L x
    exact ⟨h.point t, by simp [h.point_of_notMem ht]⟩
  obtain ⟨P, general⟩ :=
    Infinite.exists_notMem_finset {0, h.point z, h.point (z + w), h.point z + h.point w}
  obtain ⟨t, rfl⟩ := h.point_surjective P
  have first : h.point (t - z) = h.point t - h.point z := h.point_sub_of_ne (by grind) (by grind)
  refine sub_right_injective (b := h.point t) ?_
  calc h.point t - h.point (z + w) = h.point (t - z - w) := by
        rw [sub_sub, h.point_sub_of_ne] <;> grind
    _ = h.point t - (h.point z + h.point w) := by rw [h.point_sub_of_ne] <;> grind

theorem lattice_eq {L' : PeriodPair} (h' : W.IsPeriodPair L') : L.lattice = L'.lattice := by

  ext w
  have general (L : PeriodPair) : ∃ u, u ∉ L.lattice ∧ u + w ∉ L.lattice := by
    simpa [add_comm] using! (L.isConnected_notMem_lattice L 0 w).nonempty
  obtain ⟨u, hu⟩ := general L
  obtain ⟨v, hv⟩ := general L'
  have agree : h.point w = h'.point w := by
    simpa [point_add] using h.point_add_sub_point_eq h' hu hv
  rw [← h.point_eq_zero_iff, ← h'.point_eq_zero_iff, agree]

end IsPeriodPair

end WeierstrassCurve

namespace Modular

variable (τ : ℍ)

noncomputable def weierstrassCurve : WeierstrassCurve ℂ := ⟨0, 0, 0, -E₄ τ / 48, -E₆ τ / 864⟩

@[simp] theorem weierstrassCurve_c₄ : (weierstrassCurve τ).c₄ = E₄ τ := by
  grind [weierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

@[simp] theorem weierstrassCurve_c₆ : (weierstrassCurve τ).c₆ = E₆ τ := by
  grind [weierstrassCurve, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₆]

@[simp] theorem weierstrassCurve_Δ : (weierstrassCurve τ).Δ = discriminant τ := by
  have relation : 1728 * (weierstrassCurve τ).Δ = E₄ τ ^ 3 - E₆ τ ^ 2 := by
    simpa using (weierstrassCurve τ).c_relation
  simp [discriminant_eq_E₄_cube_sub_E₆_sq, ← relation]

instance : (weierstrassCurve τ).IsElliptic := ⟨by simp [discriminant_ne_zero]⟩

open WeierstrassCurve PeriodPair in

theorem exists_isPeriodPair {τ : ℍ} {W : WeierstrassCurve ℂ} {C : VariableChange ℂ}
    (hC : C • weierstrassCurve τ = W) :
    ∃ L, W.IsPeriodPair L ∧ ∀ z, 2 * π * C.u.1 * z ∈ L.lattice ↔ z ∈ (periodPair τ).lattice := by
  have ne : 2 * π * C.u.1 ≠ 0 := by simp
  obtain ⟨L, hL⟩ := exists_mul_mem_iff (periodPair τ) ne

  have G_eq k (hk : 3 ≤ k) : L.G k = 2 * riemannZeta k * E hk τ / (2 * π * C.u.1) ^ k := by
    rw [G_eq_div_of_mul_mem_iff ne hL, periodPair_G]
  subst hC
  refine ⟨L, ⟨?_, ?_⟩, hL⟩
  · suffices 60 * L.G 4 = C.u⁻¹ ^ 4 * E₄ τ / 12 by simpa [variableChange_c₄]
    simp [G_eq, riemannZeta_four]
    field
  · suffices 140 * L.G 6 = C.u⁻¹ ^ 6 * E₆ τ / 216 by simpa [variableChange_c₆]
    simp [G_eq, riemannZeta_six]
    field

open WeierstrassCurve PeriodPair in

theorem exists_uniformisation {τ : ℍ} {W : WeierstrassCurve ℂ} [W.IsElliptic] {C : VariableChange ℂ}
    (hC : C • weierstrassCurve τ = W) :
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧
      (∀ z, φ z = 0 ↔ z ∈ (periodPair τ).lattice) ∧ ∀ z ∉ (periodPair τ).lattice, ∃ y hxy,
        φ z = .some (℘[periodPair τ] z / (2 * π * C.u.1) ^ 2 - W.b₂ / 12) y hxy := by

  obtain ⟨L, h, mem_iff⟩ := exists_isPeriodPair hC
  have hc : 2 * π * C.u.1 ≠ 0 := by simp
  refine ⟨.mk' (fun z => h.point (2 * π * C.u.1 * z)) fun z z' => by rw [mul_add, h.point_add],
    h.point_surjective.comp (mul_left_surjective₀ hc),
    fun z => h.point_eq_zero_iff.trans (mem_iff z), fun z hz => ?_⟩
  rw [← weierstrassP_mul hc mem_iff]
  exact ⟨_, _, h.point_of_notMem ((mem_iff z).not.2 hz)⟩

end Modular

end ComplexCurve

section CMPeriod

/-!
A complex multiplier and its field of definition up to sign. Normalising
the abscissa by b₂/12 makes the same formula valid at the origin. The
trace formula is algebraic and only uses translations by the finite kernel.
-/

open PeriodPair UpperHalfPlane WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace CMPeriod

/-- An additive map determined pointwise up to sign has a single global sign. -/
theorem uniform_sign {G H : Type} [AddCommGroup G] [AddCommGroup H] (f g : G →+ H)
    (h : ∀ P, f P = g P ∨ f P = -g P) :
    (∀ P, f P = g P) ∨ (∀ P, f P = -g P) := by
  by_cases he : ∀ P, f P = g P
  · exact Or.inl he
  right
  obtain ⟨P, hP⟩ := not_forall.mp he
  intro Q
  rcases h (P + Q) with ha | ha
  · rw [map_add, map_add] at ha
    refine (h Q).resolve_left fun hQ => hP ?_
    rw [hQ] at ha
    exact add_right_cancel ha
  · rw [map_add, map_add, neg_add, (h P).resolve_left hP] at ha
    exact add_left_cancel ha

section Coordinates

variable {K : Type} [Field K] {W : WeierstrassCurve K}

/-- Normalised abscissa, with the same value at infinity as ℘ at a period. -/
def X (W : WeierstrassCurve K) : W.toAffine.Point → K
  | .zero => 0
  | .some x _ _ => x + W.b₂ / 12

theorem eq_or_neg_of_X {P Q : W.toAffine.Point} (hz : P = 0 ↔ Q = 0)
    (hx : X W P = X W Q) : P = Q ∨ P = -Q := by
  cases P with
  | zero => exact Or.inl (hz.mp rfl).symm
  | some x y h =>
    cases Q with
    | zero => exact Or.inl (hz.mpr rfl)
    | some x' y' h' =>
      change x + W.b₂ / 12 = x' + W.b₂ / 12 at hx
      exact Point.X_eq_iff.mp (add_right_cancel hx)

variable [DecidableEq K] {d : ℕ}

/-- All data needed for arithmetic descent, independently of any torsion level. -/
structure Certificate (W : WeierstrassCurve K) (d : ℕ) where
  U : W.toAffine.Point →+ W.toAffine.Point
  positive : 0 < d
  sq : ∀ P, U (U P) + d • P = 0
  kernel : Finset W.toAffine.Point
  mem : ∀ P, P ∈ kernel ↔ U P = 0
  trace : ∀ P, ∑ Q ∈ kernel, (X W (P + Q) - X W Q) = -(d : K) * X W (U P)
  finite : ∀ n : ℕ, 0 < n → {P : W.toAffine.Point | n • P = 0}.Finite
  card : ∀ n : ℕ, 0 < n → Nat.card (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ)) = n ^ 2

theorem Certificate.killed (c : Certificate W d) {Q : W.toAffine.Point}
    (hQ : Q ∈ c.kernel) : d • Q = 0 := by
  have h := c.sq Q
  rw [(c.mem Q).mp hQ, map_zero, zero_add] at h
  exact h

/-- It suffices that the action preserves the kernel as a set. -/
theorem Certificate.sign [CharZero K] (c : Certificate W d) (σ : K →+* K)
    (A : W.toAffine.Point →+ W.toAffine.Point) (hi : Function.Injective A)
    (hx : ∀ P, X W (A P) = σ (X W P))
    (keep : ∀ Q ∈ c.kernel, A Q ∈ c.kernel) :
    (∀ P, A (c.U P) = c.U (A P)) ∨ (∀ P, A (c.U P) = -c.U (A P)) := by
  have onto : Set.SurjOn A (c.kernel : Set W.toAffine.Point) c.kernel :=
    Finset.surjOn_of_injOn_of_card_le (s := c.kernel) (t := c.kernel) A
      (fun _ h => keep _ h) hi.injOn le_rfl
  apply uniform_sign (A.comp c.U) (c.U.comp A)
  intro P
  change A (c.U P) = c.U (A P) ∨ A (c.U P) = -c.U (A P)
  apply eq_or_neg_of_X
  · constructor
    · intro h
      have h0 : c.U P = 0 := hi (h.trans (map_zero A).symm)
      exact (c.mem _).mp (keep _ ((c.mem _).mpr h0))
    · intro h
      obtain ⟨Q, hQ, he⟩ := onto ((c.mem _).mpr h)
      have e : Q = P := hi he
      subst Q
      rw [(c.mem _).mp hQ, map_zero]
  · apply mul_left_cancel₀ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr c.positive.ne') :
      -(d : K) ≠ 0)
    calc
      -(d : K) * X W (A (c.U P)) = σ (-(d : K) * X W (c.U P)) := by
        rw [hx, map_mul, map_neg, map_natCast]
      _ = σ (∑ Q ∈ c.kernel, (X W (P + Q) - X W Q)) := congrArg σ (c.trace P).symm
      _ = ∑ Q ∈ c.kernel, (X W (A P + Q) - X W Q) := by
        rw [map_sum]
        refine Finset.sum_nbij A keep hi.injOn onto ?_
        intro Q _
        rw [map_sub, ← hx, ← hx, map_add]
      _ = _ := c.trace (A P)

variable {F : Type} [Field F] [Algebra F K] {E : WeierstrassCurve F}

theorem X_map {K' : Type} [Field K'] [DecidableEq K'] [Algebra F K']
    (ι : K →ₐ[F] K') (P : (E.toAffine.baseChange K).Point) :
    X (E.baseChange K') (Point.map (W' := E.toAffine) ι P) = ι (X (E.baseChange K) P) := by
  cases P with
  | zero => exact (map_zero ι).symm
  | some x y h =>
    change ι x + (E.baseChange K').b₂ / 12 = ι (x + (E.baseChange K).b₂ / 12)
    rw [map_add, map_div₀, map_ofNat]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, ι.commutes]

/-- Automorphisms over the field of the curve fixing d-torsion act on U by a sign. -/
theorem Certificate.sign_map [CharZero K] (c : Certificate (E.baseChange K) d)
    (σ : K ≃ₐ[F] K)
    (fixD : ∀ P : (E.toAffine.baseChange K).Point, d • P = 0 →
      Point.map (W' := E.toAffine) σ.toAlgHom P = P) :
    let A := Point.map (W' := E.toAffine) σ.toAlgHom
    (∀ P, A (c.U P) = c.U (A P)) ∨ (∀ P, A (c.U P) = -c.U (A P)) :=
  c.sign σ.toAlgHom.toRingHom (Point.map (W' := E.toAffine) σ.toAlgHom)
    (Point.map_injective (W' := E.toAffine) σ.toAlgHom)
    (X_map (E := E) σ.toAlgHom) (fun Q hQ => by
      rw [fixD Q (c.killed hQ)]
      exact hQ)

/-- Fixing just the affine abscissae of nonzero d-torsion is already enough. -/
theorem Certificate.sign_of_x [CharZero K] (c : Certificate (E.baseChange K) d)
    (σ : K ≃ₐ[F] K)
    (fixX : ∀ (x y : K) (h : (E.toAffine.baseChange K).Nonsingular x y),
      d • Point.some x y h = 0 → σ x = x) :
    let A := Point.map (W' := E.toAffine) σ.toAlgHom
    (∀ P, A (c.U P) = c.U (A P)) ∨ (∀ P, A (c.U P) = -c.U (A P)) := by
  let A := Point.map (W' := E.toAffine) σ.toAlgHom
  refine c.sign σ.toAlgHom.toRingHom A (Point.map_injective (W' := E.toAffine) σ.toAlgHom)
    (X_map (E := E) σ.toAlgHom) ?_
  intro Q hQ
  have he : A Q = Q ∨ A Q = -Q := by
    cases Q with
    | zero => exact Or.inl (map_zero A)
    | some x y h =>
      dsimp only [A, Point.map_some]
      exact Point.X_eq_iff.mp (fixX x y h (c.killed hQ))
  rcases he with h | h
  · rwa [h]
  · rw [h, c.mem, map_neg, (c.mem _).mp hQ, neg_zero]

end Coordinates

section Count

private theorem lattice_div (Λ : PeriodPair) {n : ℕ} (hn : 0 < n) (u : ℤ × ℤ) :
    (Λ.latticeEquivProd.symm u).val / n ∈ Λ.lattice ↔
      (n : ℤ) ∣ u.1 ∧ (n : ℤ) ∣ u.2 := by
  let e := Λ.latticeEquivProd.symm
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · intro h
    let v : Λ.lattice := ⟨(e u).val / n, h⟩
    have he : u = (n : ℤ) • e.symm v := by
      apply e.injective
      rw [map_smul, e.apply_symm_apply]
      apply Subtype.ext
      change (e u).val = (n : ℤ) • ((e u).val / n)
      rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hn']
    refine ⟨⟨(e.symm v).1, ?_⟩, ⟨(e.symm v).2, ?_⟩⟩
    · have hz : u.1 = (n : ℤ) • (e.symm v).1 := congrArg Prod.fst he
      rwa [zsmul_eq_mul] at hz
    · have hz : u.2 = (n : ℤ) • (e.symm v).2 := congrArg Prod.snd he
      rwa [zsmul_eq_mul] at hz
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hu : u = (n : ℤ) • (i, j) := by
      apply Prod.ext
      · change u.1 = (n : ℤ) • i
        rw [zsmul_eq_mul, Int.cast_id, hi]
      · change u.2 = (n : ℤ) • j
        rw [zsmul_eq_mul, Int.cast_id, hj]
    change (e u).val / n ∈ Λ.lattice
    rw [hu, map_smul]
    change ((n : ℤ) • (e (i, j)).val) / (n : ℂ) ∈ Λ.lattice
    rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hn']
    exact (e _).property

/-- Count the n-torsion by dividing both generators of the period lattice by n. -/
theorem card_torsion {G : Type} [AddCommGroup G] {Λ : PeriodPair} {φ : ℂ →+ G}
    (surj : Function.Surjective φ) (per : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    {n : ℕ} (hn : 0 < n) :
    Nat.card (AddSubgroup.torsionBy G (n : ℤ)) = n ^ 2 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let e := Λ.latticeEquivProd.symm
  let point (u : ℤ × ℤ) := φ ((e u).val / n)
  let reduce (u : ℤ × ℤ) : ZMod n × ZMod n := (u.1, u.2)
  let rep (q : ZMod n × ZMod n) : ℤ × ℤ := (q.1.val, q.2.val)
  have hrep (q : ZMod n × ZMod n) : reduce (rep q) = q := by
    obtain ⟨a, b⟩ := q
    simp only [reduce, rep, Int.cast_natCast, ZMod.natCast_zmod_val]
  have eq (u v : ℤ × ℤ) : point u = point v ↔ reduce v = reduce u := by
    have hsub : (e u).val - (e v).val = (e (u - v)).val := by rw [map_sub]; rfl
    dsimp only [point, reduce]
    rw [← sub_eq_zero, ← map_sub, ← sub_div, per, hsub, lattice_div Λ hn]
    change ((n : ℤ) ∣ u.1 - v.1 ∧ (n : ℤ) ∣ u.2 - v.2) ↔ _
    rw [Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hkill (u : ℤ × ℤ) : n • point u = 0 := by
    dsimp only [point]
    rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn', per]
    exact (e u).property
  let f : ZMod n × ZMod n → AddSubgroup.torsionBy G (n : ℤ) := fun q =>
    ⟨point (rep q), AddSubgroup.torsionBy.nsmul_iff.mpr (hkill _)⟩
  have hi : Function.Injective f := by
    intro q q' h
    have hq := (eq (rep q) (rep q')).mp (congrArg Subtype.val h)
    rw [hrep, hrep] at hq
    exact hq.symm
  have hs : Function.Surjective f := by
    intro P
    obtain ⟨z, hz⟩ := surj P.val
    have hP := AddSubgroup.torsionBy.nsmul_iff.mp P.property
    have hv : n • z ∈ Λ.lattice := by rw [← per, map_nsmul, hz, hP]
    let v : Λ.lattice := ⟨n • z, hv⟩
    have hval : point (e.symm v) = P.val := by
      dsimp only [point]
      rw [e.apply_symm_apply]
      change φ ((n • z) / (n : ℂ)) = P.val
      rw [nsmul_eq_mul, mul_div_cancel_left₀ _ hn', hz]
    refine ⟨reduce (e.symm v), Subtype.ext ?_⟩
    exact ((eq (rep (reduce (e.symm v))) (e.symm v)).mpr
      (hrep (reduce (e.symm v))).symm).trans hval
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩), Nat.card_prod, Nat.card_zmod, sq]

end Count

/-- Produce a certificate whose endomorphism acts by α on the given cover. -/
theorem of_uniformisation (W : WeierstrassCurve ℂ) (Λ : PeriodPair)
    (φ : ℂ →+ W.toAffine.Point) (surj : Function.Surjective φ)
    (per : ∀ z, φ z = 0 ↔ z ∈ Λ.lattice)
    (a : ℂ) (hx : ∀ z, X W (φ z) = ℘[Λ] z / a)
    (α : ℂ) (hα : α ≠ 0) (d : ℕ) (hd : 0 < d) (hsq : α ^ 2 = -(d : ℂ))
    (stable : ∀ z ∈ Λ.lattice, α * z ∈ Λ.lattice) :
    ∃ c : Certificate W d, ∀ z : ℂ, c.U (φ z) = φ (α * z) := by
  obtain ⟨U, act⟩ := exists_mul surj per stable
  have hs (P : W.toAffine.Point) : U (U P) + d • P = 0 := by
    obtain ⟨z, rfl⟩ := surj P
    rw [act, act, ← mul_assoc, ← sq, hsq, neg_mul, ← nsmul_eq_mul,
      map_neg, map_nsmul, neg_add_cancel]
  have fin : {P : W.toAffine.Point | U P = 0}.Finite := by
    apply (finite_torsion surj per hd).subset
    intro P hP
    have h := hs P
    change U P = 0 at hP
    rw [hP, map_zero, zero_add] at h
    exact h
  have mem (P : W.toAffine.Point) : P ∈ fin.toFinset ↔ U P = 0 := fin.mem_toFinset
  have tr (P : W.toAffine.Point) := trace_formula surj per hα U act fin.toFinset mem (X W) a hx P
  refine ⟨⟨U, hd, hs, fin.toFinset, mem, ?_, fun _ hn => finite_torsion surj per hn,
    fun _ hn => card_torsion surj per hn⟩, act⟩
  intro P
  rw [← hsq]
  exact tr P

/-- A lattice multiplier for the modular uniformisation of any isomorphic model. -/
theorem exists_certificate (τ : ℍ) (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (C : VariableChange ℂ) (hC : C • Modular.weierstrassCurve τ = W)
    (α : ℂ) (hα : α ≠ 0) (d : ℕ) (hd : 0 < d) (hsq : α ^ 2 = -(d : ℂ))
    (stable : ∀ z ∈ (Modular.periodPair τ).lattice, α * z ∈ (Modular.periodPair τ).lattice) :
    Nonempty (Certificate W d) := by
  obtain ⟨φ, surj, per, affine⟩ := Modular.exists_uniformisation hC
  let a := (2 * Real.pi * C.u.val : ℂ) ^ 2
  have hx (z : ℂ) : X W (φ z) = ℘[Modular.periodPair τ] z / a := by
    by_cases hz : z ∈ (Modular.periodPair τ).lattice
    · have hp : ℘[Modular.periodPair τ] z = 0 :=
        (Modular.periodPair τ).weierstrassP_coe ⟨z, hz⟩
      rw [(per _).mpr hz, hp, zero_div]
      rfl
    obtain ⟨y, hxy, he⟩ := affine z hz
    rw [he]
    change ℘[Modular.periodPair τ] z / a - W.b₂ / 12 + W.b₂ / 12 = _
    rw [sub_add_cancel]
  obtain ⟨c, _⟩ := of_uniformisation W (Modular.periodPair τ) φ surj per a hx
    α hα d hd hsq stable
  exact ⟨c⟩

end CMPeriod
end

end CMPeriod
