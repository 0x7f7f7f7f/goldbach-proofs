import Mathlib
import Lib.General.Geometry.GaloisCovers
import Lib.PadicHodge.PeriodRings.Ainf
import Conjectures.Goldbach.Ogp01Holomorphic.Direct
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.MellinNonvanishing
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.GaussianHeckeAvatar
-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 2 Contract: Full GRH and Holomorphic Logarithm for Gaussian Hecke L-Functions

For every modulus `q ≥ 1`, Dirichlet character `χ : DirichletCharacter ℂ q`, and frequency
`k ≥ 1`, establishes the Stage 2 contract:

`∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {s | 1 / 2 < s.re} ∧`
`(∀ s, 1 / 2 < s.re → gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * k) s = Complex.exp (G s)) ∧`
`(∀ s, 1 < s.re → G s = LSeries (gGrossenLogCoeffM (liftDirichletToGaussian q χ) (8 * k)) s)`.

In particular, `gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * k) s ≠ 0` for all
`s : ℂ` with `1 / 2 < s.re`, and `G` serves directly as its holomorphic logarithm in Stage 3.
-/

namespace GaussianNormMinor

open scoped BigOperators Classical Topology Pointwise
open NumberField CurveBSD.BSDSpec CurveBSD.BSDSpec.Trace CurveBSD.BSDSpec.Abelian
open GaussianChen Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

noncomputable section

/-! ### Part 1: Frame-to-ClosurePlace bridge for `standard ℚ` -/

section FrameBridge

private abbrev GQ := Gal(New.Ω/ℚ)

private def valOfProlong {v : FinitePrime ℚ} (w : Prolong v) : Valuation New.Ω NNReal where
  toFun x := ⟨w.abs x, w.abs.nonneg x⟩
  map_zero' := by ext; exact w.abs.map_zero
  map_one' := by ext; exact w.abs.map_one
  map_mul' x y := by ext; exact w.abs.map_mul x y
  map_add_le_max' x y := by
    rcases le_max_iff.mp (w.nonarch x y) with h | h
    · exact le_max_of_le_left (NNReal.coe_le_coe.mp h)
    · exact le_max_of_le_right (NNReal.coe_le_coe.mp h)

private def locOfProlong {v : FinitePrime ℚ} (w : Prolong v) : New.ClosurePlace :=
  (valOfProlong w).valuationSubring

private lemma loc_member_iff {v : FinitePrime ℚ} (w : Prolong v) (x : New.Ω) :
    x ∈ locOfProlong w ↔ w.abs x ≤ 1 := by
  rw [locOfProlong, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]
  rfl

private lemma loc_weak_iff {v : FinitePrime ℚ} (w : Prolong v) (x : New.Ω) :
    (locOfProlong w).valuation x ≤ 1 ↔ w.abs x ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, loc_member_iff]

private lemma loc_strict_iff {v : FinitePrime ℚ} (w : Prolong v) (x : New.Ω) :
    (locOfProlong w).valuation x < 1 ↔ w.abs x < 1 := by
  rw [locOfProlong, ← (valOfProlong w).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one,
    ← NNReal.coe_lt_coe]
  rfl

private lemma loc_decomp {v : FinitePrime ℚ} {w : Prolong v} {g : GQ} (h : w.Decomposition g) :
    g ∈ New.decompGroup GQ (locOfProlong w) := by
  rw [New.mem_decompGroup_iff]
  intro x
  rw [loc_member_iff, loc_member_iff]
  exact iff_of_eq (congrArg (· ≤ 1) (h x))

private lemma loc_inertia {v : FinitePrime ℚ} {w : Prolong v} {g : GQ} (h : w.Inertia g) :
    g ∈ New.inertiaGroup GQ (locOfProlong w) := by
  rw [New.mem_inertiaGroup_iff]
  refine ⟨loc_decomp h.1, fun x hx => (loc_strict_iff w _).mpr ?_⟩
  rw [pow_one]
  exact h.2 x ((loc_weak_iff w _).mp hx)

private lemma loc_isFrob {v : FinitePrime ℚ} {w : Prolong v} {g : GQ} (h : w.Arithmetic g) :
    New.IsFrob (locOfProlong w) (Abelian.q v) g :=
  ⟨loc_decomp h.1, fun x hx => (loc_strict_iff w _).mpr (h.2 x ((loc_weak_iff w _).mp hx))⟩

private lemma loc_val_prime_lt_one {v : FinitePrime ℚ} (p : Nat.Primes) (hp : p.val ∣ Abelian.q v)
    (w : Prolong v) : (locOfProlong w).valuation (p.val : New.Ω) < 1 := by
  rw [loc_strict_iff]
  change w.abs p.val < 1
  rw [w.normalization p hp]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)

private lemma loc_val_nat_eq_one_of_coprime {v : FinitePrime ℚ} (p : Nat.Primes)
    (hp : p.val ∣ Abelian.q v) (w : Prolong v) {n : ℕ} (hcop : Nat.Coprime n p.val) :
    (locOfProlong w).valuation (n : New.Ω) = 1 := by
  have hle : (locOfProlong w).valuation (n : New.Ω) ≤ 1 := by
    rw [loc_weak_iff]
    exact (w.above (n : ℚ)).mpr (by
      have hint : IsIntegral ℤ (n : ℚ) := isIntegral_natCast n
      exact v.valuation_le_one ⟨(n : ℚ), hint⟩)
  refine hle.eq_or_lt.resolve_right fun hlt => ?_
  have hbez : (Nat.gcd n p.val : ℤ) = (n : ℤ) * Nat.gcdA n p.val + (p.val : ℤ) * Nat.gcdB n p.val :=
    Nat.gcd_eq_gcd_ab n p.val
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have h1 : (1 : New.Ω) = (n : New.Ω) * (Nat.gcdA n p.val : New.Ω) +
      (p.val : New.Ω) * (Nat.gcdB n p.val : New.Ω) := by
    have := congrArg (Int.cast : ℤ → New.Ω) hbez
    simpa using this
  have hga : (locOfProlong w).valuation (Nat.gcdA n p.val : New.Ω) ≤ 1 := by
    rw [loc_weak_iff]
    exact (w.above (Nat.gcdA n p.val : ℚ)).mpr (v.valuation_le_one ⟨_, isIntegral_intCast (Nat.gcdA n p.val)⟩)
  have hgb : (locOfProlong w).valuation (Nat.gcdB n p.val : New.Ω) ≤ 1 := by
    rw [loc_weak_iff]
    exact (w.above (Nat.gcdB n p.val : ℚ)).mpr (v.valuation_le_one ⟨_, isIntegral_intCast (Nat.gcdB n p.val)⟩)
  have ht1 : (locOfProlong w).valuation ((n : New.Ω) * (Nat.gcdA n p.val : New.Ω)) < 1 := by
    rw [map_mul]
    calc (locOfProlong w).valuation (n : New.Ω) * (locOfProlong w).valuation (Nat.gcdA n p.val : New.Ω)
        ≤ (locOfProlong w).valuation (n : New.Ω) * 1 := mul_le_mul_of_nonneg_left hga zero_le
      _ = (locOfProlong w).valuation (n : New.Ω) := mul_one _
      _ < 1 := hlt
  have ht2 : (locOfProlong w).valuation ((p.val : New.Ω) * (Nat.gcdB n p.val : New.Ω)) < 1 := by
    rw [map_mul]
    calc (locOfProlong w).valuation (p.val : New.Ω) * (locOfProlong w).valuation (Nat.gcdB n p.val : New.Ω)
        ≤ (locOfProlong w).valuation (p.val : New.Ω) * 1 := mul_le_mul_of_nonneg_left hgb zero_le
      _ = (locOfProlong w).valuation (p.val : New.Ω) := mul_one _
      _ < 1 := loc_val_prime_lt_one p hp w
  have hlt1 : (locOfProlong w).valuation (1 : New.Ω) < 1 := by
    rw [h1]
    exact (Valuation.map_add_lt _ ht1 ht2)
  rw [map_one] at hlt1
  exact lt_irrefl _ hlt1

private lemma index_rat_std (v : (standard ℚ).V) :
    (standard ℚ).index v = New.ratPlace ((standard ℚ).p v).prop := by
  by_contra h
  have hp_dvd : ((standard ℚ).p v).val ∣ Abelian.q ((standard ℚ).index v) := by
    rw [← (standard ℚ).q_eq]; exact (standard ℚ).p_dvd v
  have hv := New.valuation_eq_one_of_ne_ratPlace ((standard ℚ).p v).prop h
  have hu := ((standard ℚ).prolong v).above ((((standard ℚ).p v).val : ℚ)⁻¹) |>.mpr (by
    rw [map_inv₀, hv, inv_one])
  rw [map_inv₀, map_natCast, map_inv₀, ((standard ℚ).prolong v).normalization _ hp_dvd, inv_inv] at hu
  exact (show (1 : ℝ) < ((standard ℚ).p v).val by exact_mod_cast ((standard ℚ).p v).prop.one_lt).not_ge hu

private lemma std_q_eq_p (v : (standard ℚ).V) : (standard ℚ).q v = ((standard ℚ).p v).val := by
  rw [(standard ℚ).q_eq, index_rat_std]
  exact New.q_ratPlace _

private lemma std_p_inj : Function.Injective (standard ℚ).p := by
  intro v₁ v₂ h
  apply (standard ℚ).index.injective
  rw [index_rat_std, index_rat_std]
  simpa using congrArg (fun p : Nat.Primes => New.ratPlace p.prop) h

private lemma std_p_val_eq (v : (standard ℚ).V) :
    ((standard ℚ).p v).val = (v : Nat.Primes).val := by
  rw [← std_q_eq_p v]
  rfl

private lemma closurePlace_smul_lt_one (g : GQ) (A : New.ClosurePlace) (x : New.Ω) :
    (g • A).valuation x < 1 ↔ A.valuation (g⁻¹ • x) < 1 := by
  by_cases hx : x = 0
  · subst hx; simp [smul_zero]
  · have hgx : g⁻¹ • x ≠ 0 := by
      intro h0
      have := congrArg (g • ·) h0
      rw [smul_inv_smul, smul_zero] at this
      exact hx this
    have hlt_iff : ∀ (B : New.ClosurePlace) (y : New.Ω), y ≠ 0 →
        (B.valuation y < 1 ↔ ¬ B.valuation y⁻¹ ≤ 1) := fun B y hy => by
      have hne : B.valuation y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      have hmul : B.valuation y * B.valuation y⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hy, map_one]
      constructor
      · intro hlt hle
        have h1 : B.valuation y * B.valuation y⁻¹ < 1 * 1 := by
          have : B.valuation y * B.valuation y⁻¹ ≤ B.valuation y * 1 :=
            mul_le_mul_of_nonneg_left hle zero_le
          exact lt_of_le_of_lt this (by rw [mul_one, one_mul]; exact hlt)
        rw [hmul, one_mul] at h1
        exact lt_irrefl _ h1
      · intro hnot
        have hgt : 1 < B.valuation y⁻¹ := not_le.mp hnot
        by_contra hge
        have h1 : 1 ≤ B.valuation y := not_lt.mp hge
        have h2 : 1 * B.valuation y⁻¹ ≤ B.valuation y * B.valuation y⁻¹ :=
          mul_le_mul_of_nonneg_right h1 zero_le
        rw [one_mul, hmul] at h2
        exact hgt.not_ge h2
    rw [hlt_iff (g • A) x hx, hlt_iff A (g⁻¹ • x) hgx,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    have hinv : g⁻¹ • x⁻¹ = (g⁻¹ • x)⁻¹ := map_inv₀ (g⁻¹ : New.Ω ≃ₐ[ℚ] New.Ω) x
    rw [hinv]

private lemma coe_mul_int_val {E : Type*} [Field E] (n : ℤ) (y : 𝓞 E) :
    (((n : 𝓞 E) * y : 𝓞 E) : E) = (n : E) * (y : E) := by
  change (algebraMap (𝓞 E) E) ((n : 𝓞 E) * y) = (n : E) * (y : E)
  rw [map_mul, map_intCast]

end FrameBridge

/-! ### Part 2: Cyclotomic coefficient field `E`, character lifts `χ_E` and `χ_ℓ`, and `Algebra ℚ_[ℓ] ℂ` -/

private lemma exists_algebra_padic_complex (ℓ : Nat.Primes) : Nonempty (Algebra ℚ_[ℓ] ℂ) := by
  have : Fact ℓ.val.Prime := ⟨ℓ.prop⟩
  obtain ⟨φ, _⟩ := New.exists_ringEquiv_extend New.mk_complex_eq_mk_padicAlgCl
    (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl ℓ.val))
    (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl ℓ.val)).injective
  exact ⟨(φ.symm.toRingHom.comp (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ.val))).toAlgebra⟩

private lemma descend_translates {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {G : Type} [Group G]
    (a b : G → ℚ_[ℓ])
    (h : (fun g => algebraMap ℚ_[ℓ] ℂ (a g)) ∈
      CurveBSD.BSDSpec.Trace.translates (fun g => algebraMap ℚ_[ℓ] ℂ (b g))) :
    a ∈ Submodule.span ℚ_[ℓ] (Set.range (fun x h => b (x * h))) := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ_[ℓ] ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ_[ℓ] ℂ).injective)
  have h1 : ∀ x : ℚ_[ℓ], r (algebraMap ℚ_[ℓ] ℂ x) = x := LinearMap.congr_fun hr
  have h2 : ∀ v : G → ℂ, v ∈ CurveBSD.BSDSpec.Trace.translates (fun g => algebraMap ℚ_[ℓ] ℂ (b g)) →
      ∀ z : ℂ, (fun g => r (z * v g)) ∈ Submodule.span ℚ_[ℓ] (Set.range (fun x h => b (x * h))) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      intro z
      obtain ⟨x, rfl⟩ := hv
      have he : (fun g => r (z * algebraMap ℚ_[ℓ] ℂ (b (x * g)))) =
          r z • (fun g => b (x * g)) := by
        funext g
        rw [mul_comm, ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
    | zero =>
      intro z
      simp only [Pi.zero_apply, mul_zero, map_zero]
      exact Submodule.zero_mem _
    | add v u _ _ hv hu =>
      intro z
      simp only [Pi.add_apply, mul_add, map_add]
      exact Submodule.add_mem _ (hv z) (hu z)
    | smul c v _ hv =>
      intro z
      simpa [mul_assoc] using hv (z * c)
  simpa only [one_mul, h1] using h2 _ h 1

/-- Index-2 open normal subgroup `H = Gal(New.Ω / QGauss) = ker (cyclotomicCharMod Ω 4)` inside `GQ`. -/
private def HGauss : Subgroup GQ := (New.cyclotomicCharMod New.Ω 4).ker

private lemma HGauss_isOpen : HGauss.IsOpen :=
  (New.isOpen_ker_cyclotomicCharMod (Ω := New.Ω) (Γ := GQ) (K := ℚ) (N := 4)).out

private lemma HGauss_normal : HGauss.Normal := MonoidHom.normal_ker _

private lemma mem_HGauss_iff (g : GQ) : g ∈ HGauss ↔ g • iΩ = iΩ := by
  have hi4 : IsPrimitiveRoot iΩ 4 := by
    rw [IsPrimitiveRoot.iff_def]
    have h4 : iΩ ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, iΩ_sq]; norm_num
    have h2 : iΩ ^ 2 ≠ 1 := by
      rw [iΩ_sq]
      intro h
      have : (2 : New.Ω) = 0 := by linear_combination -h
      exact two_ne_zero this
    refine ⟨h4, fun l hl => ?_⟩
    have hmod : l % 4 = 0 := by
      have hrem : iΩ ^ (l % 4) = 1 := by
        have hdiv : l = 4 * (l / 4) + l % 4 := (Nat.div_add_mod l 4).symm
        rw [hdiv, pow_add, pow_mul, h4, one_pow, one_mul] at hl
        exact hl
      have hcases : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
      rcases hcases with h | h | h | h
      · exact h
      · rw [h, pow_one] at hrem
        have := congrArg (· ^ 2) hrem
        rw [one_pow] at this; exact absurd this h2
      · rw [h] at hrem; exact absurd hrem h2
      · rw [h] at hrem
        have := congrArg (· ^ 2) hrem
        rw [← pow_mul, show 3 * 2 = 4 + 2 by rfl, pow_add, h4, one_mul, one_pow] at this
        exact absurd this h2
    exact Nat.dvd_of_mod_eq_zero hmod
  constructor
  · intro hg
    rw [HGauss, MonoidHom.mem_ker] at hg
    have h1 := New.smul_eq_pow_cyclotomicCharMod (Γ := GQ) (N := 4) g hi4.pow_eq_one
    rw [hg, Units.val_one, show (1 : ZMod 4).val = 1 by decide, pow_one] at h1
    exact h1
  · intro hg
    rw [HGauss, MonoidHom.mem_ker]
    apply Units.ext
    rw [Units.val_one]
    have h := New.cyclotomicCharMod_eq_of_isPrimitiveRoot (Γ := GQ) hi4 (by simpa using hg : g • iΩ = iΩ ^ 1)
    simpa using h

/-- Continuous isomorphism from `HGauss` to `Gal(New.Ω / QGauss)`. -/
private def restrictToHGauss : Gal(New.Ω/QGauss) →* HGauss :=
  (AlgEquiv.restrictScalarsHom ℚ).codRestrict HGauss fun g => by
    rw [mem_HGauss_iff]
    change g (algebraMap QGauss New.Ω iQ) = algebraMap QGauss New.Ω iQ
    exact g.commutes iQ

private lemma bijective_restrictToHGauss : Function.Bijective restrictToHGauss := by
  constructor
  · intro g₁ g₂ h
    ext x
    have := congrArg (fun u : HGauss => (u : GQ) x) h
    exact this
  · rintro ⟨g, hg⟩
    have hfix : ∀ x : QGauss, g (x : New.Ω) = (x : New.Ω) := by
      intro x
      obtain ⟨r, s, hx⟩ := exists_rat_decomp_QGauss x
      have hx' : (x : New.Ω) = (r : New.Ω) + (s : New.Ω) * iΩ := by
        have := congrArg (algebraMap QGauss New.Ω) hx
        simpa [iQ_coe] using this
      rw [hx', map_add, map_mul, map_ratCast, map_ratCast]
      change (r : New.Ω) + (s : New.Ω) * (g • iΩ) = (r : New.Ω) + (s : New.Ω) * iΩ
      rw [(mem_HGauss_iff g).mp hg]
    let g' : Gal(New.Ω/QGauss) :=
      { g.toRingEquiv with commutes' := fun x => hfix x }
    refine ⟨g', Subtype.ext ?_⟩
    ext x; rfl

private lemma continuous_restrictToHGauss : Continuous restrictToHGauss := by
  have hc : Continuous (AlgEquiv.restrictScalarsHom ℚ : Gal(New.Ω/QGauss) →* GQ) :=
    New.continuous_of_equivariant_emb (RingHom.id New.Ω) fun _ _ => rfl
  exact hc.subtype_mk _

/-- Continuous group isomorphism `HGauss ≃* Gal(New.Ω / QGauss)`. -/
private def liftHGauss : HGauss ≃* Gal(New.Ω/QGauss) :=
  (MulEquiv.ofBijective restrictToHGauss bijective_restrictToHGauss).symm

private lemma continuous_liftHGauss : Continuous liftHGauss := by
  let h := continuous_restrictToHGauss.homeoOfEquivCompactToT2
    (f := (MulEquiv.ofBijective restrictToHGauss bijective_restrictToHGauss).toEquiv)
  exact h.continuous_invFun

private lemma liftHGauss_smul (g : HGauss) (x : New.Ω) :
    liftHGauss g • x = (g : GQ) • x := by
  have h : restrictToHGauss (liftHGauss g) = g :=
    (MulEquiv.ofBijective restrictToHGauss bijective_restrictToHGauss).apply_symm_apply g
  have hval := congrArg (fun u : HGauss => (u : GQ) x) h
  exact hval

/-- Chosen complex conjugation element `τ ∈ GQ` with `τ • iΩ = -iΩ` and `τ ∉ HGauss`. -/
private def tauQ : GQ :=
  (New.cyclotomicCharMod_surjective 4 (-1 : (ZMod 4)ˣ)).choose

private lemma tauQ_cyclotomic : New.cyclotomicCharMod New.Ω 4 tauQ = -1 :=
  (New.cyclotomicCharMod_surjective 4 (-1 : (ZMod 4)ˣ)).choose_spec

private lemma tauQ_notMem_HGauss : tauQ ∉ HGauss := by
  rw [HGauss, MonoidHom.mem_ker, tauQ_cyclotomic]
  decide

private lemma tauQ_smul_iΩ : tauQ • iΩ = -iΩ := by
  have h4 : iΩ ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, iΩ_sq]; norm_num
  have h := New.smul_eq_pow_cyclotomicCharMod (Γ := GQ) (N := 4) tauQ h4
  rw [tauQ_cyclotomic] at h
  have hval : ((-1 : (ZMod 4)ˣ) : ZMod 4).val = 3 := by decide
  rw [hval] at h
  calc tauQ • iΩ = iΩ ^ 3 := h
    _ = iΩ ^ 2 * iΩ := by ring
    _ = -iΩ := by rw [iΩ_sq]; ring

private lemma HGauss_index_two (g : GQ) (hg : g ∉ HGauss) : tauQ⁻¹ * g ∈ HGauss := by
  rw [HGauss, MonoidHom.mem_ker] at hg ⊢
  rw [map_mul, map_inv, tauQ_cyclotomic]
  have hcases : New.cyclotomicCharMod New.Ω 4 g = 1 ∨ New.cyclotomicCharMod New.Ω 4 g = -1 := by
    generalize New.cyclotomicCharMod New.Ω 4 g = u
    fin_cases u <;> decide
  rcases hcases with h1 | hneg
  · exact absurd h1 hg
  · rw [hneg]; decide

private lemma tauQ_sq_mem_HGauss : tauQ * tauQ ∈ HGauss := by
  rw [HGauss, MonoidHom.mem_ker, map_mul, tauQ_cyclotomic]
  decide

private lemma inducedHecke_central {ℓ : Nat.Primes} [Fact ℓ.val.Prime]
    (μ : Gal(New.Ω/QGauss) →* ℚ_[ℓ]ˣ) (g h : GQ) :
    (if hgh : g * h ∈ HGauss then
      (μ (liftHGauss ⟨g * h, hgh⟩) : ℚ_[ℓ]) +
      (μ (liftHGauss ⟨tauQ * (g * h) * tauQ⁻¹, HGauss_normal.conj_mem _ hgh tauQ⟩) : ℚ_[ℓ])
    else 0) =
    (if hhg : h * g ∈ HGauss then
      (μ (liftHGauss ⟨h * g, hhg⟩) : ℚ_[ℓ]) +
      (μ (liftHGauss ⟨tauQ * (h * g) * tauQ⁻¹, HGauss_normal.conj_mem _ hhg tauQ⟩) : ℚ_[ℓ])
    else 0) := by
  have hmem_iff : g * h ∈ HGauss ↔ h * g ∈ HGauss := by
    simp only [HGauss, MonoidHom.mem_ker, map_mul, mul_comm]
  by_cases hgh : g * h ∈ HGauss
  · have hhg : h * g ∈ HGauss := hmem_iff.mp hgh
    rw [dite_eq_left hgh, dite_eq_left hhg]
    by_cases hg : g ∈ HGauss
    · have hh : h ∈ HGauss := (HGauss.mul_mem_cancel_left hg).mp hgh
      have heq1 : μ (liftHGauss ⟨g * h, hgh⟩) = μ (liftHGauss ⟨h * g, hhg⟩) := by
        have hm1 : (⟨g * h, hgh⟩ : HGauss) = ⟨g, hg⟩ * ⟨h, hh⟩ := rfl
        have hm2 : (⟨h * g, hhg⟩ : HGauss) = ⟨h, hh⟩ * ⟨g, hg⟩ := rfl
        rw [hm1, hm2, map_mul, map_mul, map_mul, map_mul, mul_comm]
      have heq2 : μ (liftHGauss ⟨tauQ * (g * h) * tauQ⁻¹, HGauss_normal.conj_mem _ hgh tauQ⟩) =
          μ (liftHGauss ⟨tauQ * (h * g) * tauQ⁻¹, HGauss_normal.conj_mem _ hhg tauQ⟩) := by
        have hm1 : (⟨tauQ * (g * h) * tauQ⁻¹, HGauss_normal.conj_mem _ hgh tauQ⟩ : HGauss) =
            ⟨tauQ * g * tauQ⁻¹, HGauss_normal.conj_mem _ hg tauQ⟩ *
            ⟨tauQ * h * tauQ⁻¹, HGauss_normal.conj_mem _ hh tauQ⟩ := by
          apply Subtype.ext; change tauQ * (g * h) * tauQ⁻¹ = (tauQ * g * tauQ⁻¹) * (tauQ * h * tauQ⁻¹); group
        have hm2 : (⟨tauQ * (h * g) * tauQ⁻¹, HGauss_normal.conj_mem _ hhg tauQ⟩ : HGauss) =
            ⟨tauQ * h * tauQ⁻¹, HGauss_normal.conj_mem _ hh tauQ⟩ *
            ⟨tauQ * g * tauQ⁻¹, HGauss_normal.conj_mem _ hg tauQ⟩ := by
          apply Subtype.ext; change tauQ * (h * g) * tauQ⁻¹ = (tauQ * h * tauQ⁻¹) * (tauQ * g * tauQ⁻¹); group
        rw [hm1, hm2, map_mul, map_mul, map_mul, map_mul, mul_comm]
      rw [heq1, heq2]
    · have hh : h ∉ HGauss := fun hh' => hg ((HGauss.mul_mem_cancel_right hh').mp hgh)
      have htg : tauQ⁻¹ * g ∈ HGauss := HGauss_index_two g hg
      have hth : tauQ⁻¹ * h ∈ HGauss := HGauss_index_two h hh
      set g₀ : HGauss := ⟨tauQ⁻¹ * g, htg⟩
      set h₀ : HGauss := ⟨tauQ⁻¹ * h, hth⟩
      have hg_eq : g = tauQ * g₀.1 := by dsimp only [g₀]; group
      have hh_eq : h = tauQ * h₀.1 := by dsimp only [h₀]; group
      have htsq : tauQ * tauQ ∈ HGauss := tauQ_sq_mem_HGauss
      have hswap1 : μ (liftHGauss ⟨g * h, hgh⟩) =
          μ (liftHGauss ⟨tauQ * (h * g) * tauQ⁻¹, HGauss_normal.conj_mem _ hhg tauQ⟩) := by
        have hm1 : (⟨g * h, hgh⟩ : HGauss) =
            ⟨tauQ * tauQ, htsq⟩ * ⟨tauQ⁻¹ * g₀.1 * tauQ, by
              have := HGauss_normal.conj_mem g₀.1 g₀.2 tauQ⁻¹; simpa using this⟩ * h₀ := by
          apply Subtype.ext; change g * h = (tauQ * tauQ) * (tauQ⁻¹ * g₀.1 * tauQ) * h₀.1
          rw [hg_eq, hh_eq]; group
        have hm2 : (⟨tauQ * (h * g) * tauQ⁻¹, HGauss_normal.conj_mem _ hhg tauQ⟩ : HGauss) =
            ⟨tauQ * tauQ, htsq⟩ * h₀ * ⟨tauQ * g₀.1 * tauQ⁻¹, HGauss_normal.conj_mem g₀.1 g₀.2 tauQ⟩ := by
          apply Subtype.ext; change tauQ * (h * g) * tauQ⁻¹ = (tauQ * tauQ) * h₀.1 * (tauQ * g₀.1 * tauQ⁻¹)
          rw [hg_eq, hh_eq]; group
        have hconj_eq : μ (liftHGauss ⟨tauQ⁻¹ * g₀.1 * tauQ, by
              have := HGauss_normal.conj_mem g₀.1 g₀.2 tauQ⁻¹; simpa using this⟩) =
            μ (liftHGauss ⟨tauQ * g₀.1 * tauQ⁻¹, HGauss_normal.conj_mem g₀.1 g₀.2 tauQ⟩) := by
          have hrel : (⟨tauQ⁻¹ * g₀.1 * tauQ, by
                have := HGauss_normal.conj_mem g₀.1 g₀.2 tauQ⁻¹; simpa using this⟩ : HGauss) =
              (⟨tauQ * tauQ, htsq⟩ : HGauss)⁻¹ *
              ⟨tauQ * g₀.1 * tauQ⁻¹, HGauss_normal.conj_mem g₀.1 g₀.2 tauQ⟩ *
              ⟨tauQ * tauQ, htsq⟩ := by
            apply Subtype.ext
            change tauQ⁻¹ * g₀.1 * tauQ = (tauQ * tauQ)⁻¹ * (tauQ * g₀.1 * tauQ⁻¹) * (tauQ * tauQ)
            group
          set a := μ (liftHGauss ⟨tauQ * tauQ, htsq⟩)
          set b := μ (liftHGauss ⟨tauQ * g₀.1 * tauQ⁻¹, HGauss_normal.conj_mem g₀.1 g₀.2 tauQ⟩)
          have h1 : μ (liftHGauss ⟨tauQ⁻¹ * g₀.1 * tauQ, by
              have := HGauss_normal.conj_mem g₀.1 g₀.2 tauQ⁻¹; simpa using this⟩) = a⁻¹ * b * a := by
            rw [hrel, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
          rw [h1, mul_comm (a⁻¹ * b) a, ← mul_assoc, mul_inv_cancel, one_mul]
        rw [hm1, hm2, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hconj_eq]
        ac_rfl
      have hswap2 : μ (liftHGauss ⟨tauQ * (g * h) * tauQ⁻¹, HGauss_normal.conj_mem _ hgh tauQ⟩) =
          μ (liftHGauss ⟨h * g, hhg⟩) := by
        have hm1 : (⟨h * g, hhg⟩ : HGauss) =
            ⟨tauQ * tauQ, htsq⟩ * ⟨tauQ⁻¹ * h₀.1 * tauQ, by
              have := HGauss_normal.conj_mem h₀.1 h₀.2 tauQ⁻¹; simpa using this⟩ * g₀ := by
          apply Subtype.ext; change h * g = (tauQ * tauQ) * (tauQ⁻¹ * h₀.1 * tauQ) * g₀.1
          rw [hg_eq, hh_eq]; group
        have hm2 : (⟨tauQ * (g * h) * tauQ⁻¹, HGauss_normal.conj_mem _ hgh tauQ⟩ : HGauss) =
            ⟨tauQ * tauQ, htsq⟩ * g₀ * ⟨tauQ * h₀.1 * tauQ⁻¹, HGauss_normal.conj_mem h₀.1 h₀.2 tauQ⟩ := by
          apply Subtype.ext; change tauQ * (g * h) * tauQ⁻¹ = (tauQ * tauQ) * g₀.1 * (tauQ * h₀.1 * tauQ⁻¹)
          rw [hg_eq, hh_eq]; group
        have hconj_eq : μ (liftHGauss ⟨tauQ⁻¹ * h₀.1 * tauQ, by
              have := HGauss_normal.conj_mem h₀.1 h₀.2 tauQ⁻¹; simpa using this⟩) =
            μ (liftHGauss ⟨tauQ * h₀.1 * tauQ⁻¹, HGauss_normal.conj_mem h₀.1 h₀.2 tauQ⟩) := by
          have hrel : (⟨tauQ⁻¹ * h₀.1 * tauQ, by
                have := HGauss_normal.conj_mem h₀.1 h₀.2 tauQ⁻¹; simpa using this⟩ : HGauss) =
              (⟨tauQ * tauQ, htsq⟩ : HGauss)⁻¹ *
              ⟨tauQ * h₀.1 * tauQ⁻¹, HGauss_normal.conj_mem h₀.1 h₀.2 tauQ⟩ *
              ⟨tauQ * tauQ, htsq⟩ := by
            apply Subtype.ext
            change tauQ⁻¹ * h₀.1 * tauQ = (tauQ * tauQ)⁻¹ * (tauQ * h₀.1 * tauQ⁻¹) * (tauQ * tauQ)
            group
          set a := μ (liftHGauss ⟨tauQ * tauQ, htsq⟩)
          set b := μ (liftHGauss ⟨tauQ * h₀.1 * tauQ⁻¹, HGauss_normal.conj_mem h₀.1 h₀.2 tauQ⟩)
          have h1 : μ (liftHGauss ⟨tauQ⁻¹ * h₀.1 * tauQ, by
              have := HGauss_normal.conj_mem h₀.1 h₀.2 tauQ⁻¹; simpa using this⟩) = a⁻¹ * b * a := by
            rw [hrel, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]
          rw [h1, mul_comm (a⁻¹ * b) a, ← mul_assoc, mul_inv_cancel, one_mul]
        rw [hm1, hm2, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hconj_eq]
        ac_rfl
      rw [hswap1, hswap2, add_comm]
  · have hhg : h * g ∉ HGauss := fun h' => hgh (hmem_iff.mpr h')
    rw [dite_eq_right hgh, dite_eq_right hhg]

private lemma split_pow_ne_prime_pow {ℓ : Nat.Primes} [Fact ℓ.val.Prime]
    (h4 : 4 ∣ ℓ.val - 1) {p k n : ℕ} (hp_prime : p.Prime) (hp_mod4 : p % 4 = 1)
    (hk : 1 ≤ k) (z : GaussianInt)
    (hz : z = ⟨(splitLegA p : ℤ), (splitLegB p : ℤ)⟩ ∨ z = ⟨(splitLegA p : ℤ), -(splitLegB p : ℤ)⟩)
    (heq : (p : ℚ_[ℓ]) ^ n = padicEmb h4 (gaussIntToQGauss z) ^ (8 * k)) : False := by
  set a0 := splitLegA p
  set b0 := splitLegB p
  obtain ⟨hb1, hba, _, hsq⟩ := splitLegs_spec hp_prime hp_mod4
  have heq_Q : (p : QGauss) ^ n = gaussIntToQGauss z ^ (8 * k) := by
    apply (padicEmb h4).injective
    rw [map_pow, map_natCast, map_pow, heq]
  have heq_G : (p : GaussianInt) ^ n = z ^ (8 * k) := by
    apply gaussIntToQGauss_injective
    rw [map_pow, map_natCast, map_pow, heq_Q]
  have hgn_z : gnorm z = p := by
    rcases hz with rfl | rfl
    · have : (gnorm (⟨(a0 : ℤ), (b0 : ℤ)⟩ : GaussianInt) : ℤ) = (p : ℤ) := by
        rw [gnorm_eq_int]; simp only; exact_mod_cast hsq
      exact_mod_cast this
    · have : (gnorm (⟨(a0 : ℤ), -(b0 : ℤ)⟩ : GaussianInt) : ℤ) = (p : ℤ) := by
        rw [gnorm_eq_int]; simp only [neg_sq]; exact_mod_cast hsq
      exact_mod_cast this
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, pow_zero] at heq_G
    have hgn1 := congrArg gnorm heq_G
    rw [gnorm_one, gnorm_pow, hgn_z] at hgn1
    have hgt1 : 1 < p ^ (8 * k) := one_lt_pow₀ hp_prime.one_lt (by omega)
    omega
  let z' : GaussianInt := ⟨z.re, -z.im⟩
  have hz'_prime : Prime z' := by
    rcases hz with rfl | rfl
    · have hconj : Associated z' ⟨(b0 : ℤ), (a0 : ℤ)⟩ := by
        refine ⟨((mem_gUnits_iff gi).mp (by simp [gUnits])).unit, ?_⟩
        apply Zsqrtd.ext <;> simp [z', gi]
      exact hconj.prime_iff.mpr (gaussianInt_prime_of_sq_add_sq hp_prime (by linarith))
    · have hz'eq : z' = ⟨(a0 : ℤ), (b0 : ℤ)⟩ := by apply Zsqrtd.ext <;> simp [z']
      rw [hz'eq]
      exact gaussianInt_prime_of_sq_add_sq hp_prime hsq
  have hz'_dvd_p : z' ∣ (p : GaussianInt) := by
    refine ⟨z, ?_⟩
    apply Zsqrtd.ext
    · simp only [z', Zsqrtd.re_natCast, Zsqrtd.re_mul]
      have : (gnorm z : ℤ) = z.re ^ 2 + z.im ^ 2 := gnorm_eq_int z
      rw [hgn_z] at this; linarith
    · simp only [z', Zsqrtd.im_natCast, Zsqrtd.im_mul]; ring
  have hz'_dvd_z8k : z' ∣ z ^ (8 * k) := by
    rw [← heq_G]
    exact dvd_trans hz'_dvd_p (dvd_pow_self _ (by omega))
  have hz'_dvd_z : z' ∣ z := hz'_prime.dvd_of_dvd_pow hz'_dvd_z8k
  rcases hz'_dvd_z with ⟨w, hw⟩
  have hgn_w : gnorm w = 1 := by
    have hgn_z' : gnorm z' = p := by
      have : (gnorm z' : ℤ) = (p : ℤ) := by
        rw [gnorm_eq_int]; simp only [z', neg_sq]; rw [← gnorm_eq_int, hgn_z]
      exact_mod_cast this
    have hm := congrArg gnorm hw
    rw [gnorm_mul, hgn_z, hgn_z'] at hm
    have hp0 : 0 < p := hp_prime.pos
    nlinarith
  have hw_mem : w ∈ gUnits := (mem_gUnits_iff w).mpr ((isUnit_iff_gnorm_eq_one w).mpr hgn_w)
  simp only [gUnits, Finset.mem_insert, Finset.mem_singleton] at hw_mem
  rcases hw_mem with rfl | rfl | rfl | rfl <;>
    (rcases hz with rfl | rfl <;>
     have hre := congrArg Zsqrtd.re hw <;>
     have him := congrArg Zsqrtd.im hw <;>
     simp [z', gi] at hre him <;> omega)

private lemma tauQ_inv_smul_splitLegs (a0 b0 : ℕ) :
    let π₁ : 𝓞 QGauss := gaussIntEquiv ⟨(a0 : ℤ), (b0 : ℤ)⟩
    let π₂ : 𝓞 QGauss := gaussIntEquiv ⟨(a0 : ℤ), -(b0 : ℤ)⟩
    tauQ⁻¹ • ((π₁ : QGauss) : New.Ω) = ((π₂ : QGauss) : New.Ω) ∧
    tauQ⁻¹ • ((π₂ : QGauss) : New.Ω) = ((π₁ : QGauss) : New.Ω) := by
  intro π₁ π₂
  have h1 : ((π₁ : QGauss) : New.Ω) = (a0 : New.Ω) + (b0 : New.Ω) * iΩ := by
    change ((gaussIntToQGauss ⟨(a0 : ℤ), (b0 : ℤ)⟩ : QGauss) : New.Ω) = _
    rw [gaussIntToQGauss_apply]; simp [iQ_coe]
  have h2 : ((π₂ : QGauss) : New.Ω) = (a0 : New.Ω) + (-(b0 : ℤ) : New.Ω) * iΩ := by
    change ((gaussIntToQGauss ⟨(a0 : ℤ), -(b0 : ℤ)⟩ : QGauss) : New.Ω) = _
    rw [gaussIntToQGauss_apply]; simp [iQ_coe]
  have htau_inv_i : tauQ⁻¹ • iΩ = -iΩ := by
    have h := congrArg (tauQ⁻¹ • ·) tauQ_smul_iΩ
    rw [inv_smul_smul, smul_neg] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  constructor
  · rw [h1, h2, smul_add, smul_mul']
    change (tauQ⁻¹ : New.Ω ≃ₐ[ℚ] New.Ω) (a0 : New.Ω) +
      (tauQ⁻¹ : New.Ω ≃ₐ[ℚ] New.Ω) (b0 : New.Ω) * (tauQ⁻¹ • iΩ) = _
    rw [map_natCast, map_natCast, htau_inv_i]
    push_cast; ring
  · rw [h1, h2, smul_add, smul_mul']
    change (tauQ⁻¹ : New.Ω ≃ₐ[ℚ] New.Ω) (a0 : New.Ω) +
      (tauQ⁻¹ : New.Ω ≃ₐ[ℚ] New.Ω) (-(b0 : New.Ω)) * (tauQ⁻¹ • iΩ) = _
    rw [map_natCast, map_neg, map_natCast, htau_inv_i]
    ring

private lemma splitLegs_not_both_val_lt_one (v : (standard ℚ).V)
    (hp_gt4 : 4 < ((standard ℚ).p v).val) (hmod : ((standard ℚ).p v).val % 4 = 1) :
    let p := ((standard ℚ).p v).val
    let A : New.ClosurePlace := locOfProlong ((standard ℚ).prolong v)
    let π₁ : 𝓞 QGauss := gaussIntEquiv ⟨(splitLegA p : ℤ), (splitLegB p : ℤ)⟩
    let π₂ : 𝓞 QGauss := gaussIntEquiv ⟨(splitLegA p : ℤ), -(splitLegB p : ℤ)⟩
    ¬ (A.valuation ((π₁ : QGauss) : New.Ω) < 1 ∧ A.valuation ((π₂ : QGauss) : New.Ω) < 1) := by
  intro p A π₁ π₂
  rintro ⟨h1, h2⟩
  set a0 := splitLegA p
  set b0 := splitLegB p
  have hp_prime : p.Prime := ((standard ℚ).p v).prop
  have hsum : ((π₁ : QGauss) : New.Ω) + ((π₂ : QGauss) : New.Ω) = ((2 * a0 : ℕ) : New.Ω) := by
    have ha1 : ((π₁ : QGauss) : New.Ω) = (a0 : New.Ω) + (b0 : New.Ω) * iΩ := by
      change ((gaussIntToQGauss ⟨(a0 : ℤ), (b0 : ℤ)⟩ : QGauss) : New.Ω) = _
      rw [gaussIntToQGauss_apply]; simp [iQ_coe]
    have ha2 : ((π₂ : QGauss) : New.Ω) = (a0 : New.Ω) + (-(b0 : ℤ) : New.Ω) * iΩ := by
      change ((gaussIntToQGauss ⟨(a0 : ℤ), -(b0 : ℤ)⟩ : QGauss) : New.Ω) = _
      rw [gaussIntToQGauss_apply]; simp [iQ_coe]
    rw [ha1, ha2]; push_cast; ring
  have hlt : A.valuation ((2 * a0 : ℕ) : New.Ω) < 1 := by
    rw [← hsum]; exact Valuation.map_add_lt _ h1 h2
  obtain ⟨hb1, hba, _, hsq⟩ := splitLegs_spec hp_prime hmod
  have hcop2a : Nat.Coprime (2 * a0) p := by
    rw [Nat.coprime_comm]
    refine hp_prime.coprime_iff_not_dvd.mpr fun hdvd => ?_
    rcases hp_prime.dvd_mul.mp hdvd with hd2 | hda
    · have := Nat.le_of_dvd (by norm_num) hd2; omega
    · have ha_pos : 0 < a0 := by omega
      have ha_lt : a0 < p := by nlinarith
      have := Nat.le_of_dvd ha_pos hda; omega
  have heq1 := loc_val_nat_eq_one_of_coprime ((standard ℚ).p v)
    (by rw [← (standard ℚ).q_eq]; exact (standard ℚ).p_dvd v) ((standard ℚ).prolong v) hcop2a
  exact hlt.ne heq1

/-! ### Part 3: Main Stage 2 Theorem via `CurveBSD.BSDSpec.Trace.Est.mild` -/

/-- **Stage 2 Contract**: For every `q ≥ 1`, Dirichlet character `χ` mod `q`, and `k ≥ 1`,
`gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * k)` admits an explicit holomorphic
logarithm `G` on `{s : ℂ | 1 / 2 < s.re}` agreeing with `LSeries (gGrossenLogCoeffM ...)` on
`{s : ℂ | 1 < s.re}`. -/
theorem stage2_gaussian_grossen_log_analytic {q k : ℕ} [NeZero q] (hk : 1 ≤ k)
    (χ : DirichletCharacter ℂ q) :
    ∃ G : ℂ → ℂ,
      AnalyticOnNhd ℂ G {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 / 2 < s.re →
        gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) s = Complex.exp (G s)) ∧
      (∀ s : ℂ, 1 < s.re →
        G s = LSeries (gGrossenLogCoeffM (liftDirichletToGaussian q χ) (8 * (k : ℤ))) s) := by
  -- Step 1: Choose auxiliary prime `ℓ > max 4 q` with `4 * q.totient ∣ ℓ - 1`
  obtain ⟨ℓ, hℓ_gt, hℓ_dvd⟩ := exists_good_prime q
  have : Fact ℓ.val.Prime := ⟨ℓ.prop⟩
  have h4 : 4 ∣ ℓ.val - 1 := dvd_trans (dvd_mul_right 4 q.totient) hℓ_dvd
  set m : ℕ := q.totient
  have : NeZero m := ⟨(Nat.totient_pos.mpr (NeZero.pos q)).ne'⟩
  have hm_dvd : m ∣ ℓ.val - 1 := dvd_trans (dvd_mul_left m 4) hℓ_dvd
  obtain ⟨_alg⟩ := exists_algebra_padic_complex ℓ
  -- Step 2: Build cyclotomic coefficient field `E = CyclotomicField m ℚ` with embeddings `ι : E →+* ℂ` and `localMap : E →+* ℚ_[ℓ]`
  let E := CyclotomicField m ℚ
  have : IsCyclotomicExtension {m} ℚ E := CyclotomicField.isCyclotomicExtension m ℚ
  have : NumberField E := IsCyclotomicExtension.numberField {m} ℚ E
  have hirr : Irreducible (Polynomial.cyclotomic m ℚ) := Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)
  let ζE : E := IsCyclotomicExtension.zeta m ℚ E
  have hζE : IsPrimitiveRoot ζE m := IsCyclotomicExtension.zeta_spec m ℚ E
  let ζC : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hζC : IsPrimitiveRoot ζC m := Complex.isPrimitiveRoot_exp m (NeZero.ne m)
  obtain ⟨ζL_int, hζL_int⟩ := exists_padicInt_primitiveRoot (m := m) (ℓ := ℓ.val) hm_dvd
  let ζL : ℚ_[ℓ] := (ζL_int : ℚ_[ℓ])
  have hζL : IsPrimitiveRoot ζL m :=
    hζL_int.map_of_injective (f := algebraMap ℤ_[ℓ] ℚ_[ℓ]) Subtype.val_injective
  let ι_alg : E →ₐ[ℚ] ℂ :=
    (hζE.embeddingsEquivPrimitiveRoots ℂ hirr).symm ⟨ζC, (mem_primitiveRoots (NeZero.pos m)).mpr hζC⟩
  let loc_alg : E →ₐ[ℚ] ℚ_[ℓ] :=
    (hζE.embeddingsEquivPrimitiveRoots ℚ_[ℓ] hirr).symm ⟨ζL, (mem_primitiveRoots (NeZero.pos m)).mpr hζL⟩
  have hι_ζ : ι_alg ζE = ζC := by
    have h := (hζE.embeddingsEquivPrimitiveRoots ℂ hirr).apply_symm_apply
      ⟨ζC, (mem_primitiveRoots (NeZero.pos m)).mpr hζC⟩
    exact congrArg Subtype.val h
  have hloc_ζ : loc_alg ζE = ζL := by
    have h := (hζE.embeddingsEquivPrimitiveRoots ℚ_[ℓ] hirr).apply_symm_apply
      ⟨ζL, (mem_primitiveRoots (NeZero.pos m)).mpr hζL⟩
    exact congrArg Subtype.val h
  -- Lift `χ : (ZMod q)ˣ →* ℂˣ` to `χE : (ZMod q)ˣ →* Eˣ`
  have hχ_pow : ∀ u : (ZMod q)ˣ, (χ (u : ZMod q)) ^ m = 1 := by
    intro u
    rw [← map_pow, ← Units.val_pow_eq_pow_val]
    have hcard : Fintype.card (ZMod q)ˣ = m := ZMod.card_units_eq_totient q
    rw [← hcard, pow_card_eq_one, Units.val_one, map_one]
  have hχ_exp : ∀ u : (ZMod q)ˣ, ∃ e : ℕ, χ (u : ZMod q) = ζC ^ e := by
    intro u
    obtain ⟨e, _, he⟩ := hζC.eq_pow_of_pow_eq_one (hχ_pow u)
    exact ⟨e, he.symm⟩
  choose expOf hExpOf using hχ_exp
  let ζEu : Eˣ := Units.mk0 ζE (hζE.ne_zero (NeZero.ne m))
  let χE : (ZMod q)ˣ →* Eˣ :=
    { toFun := fun u => ζEu ^ expOf u
      map_one' := by
        apply Units.ext
        apply ι_alg.injective
        rw [Units.val_one, map_one, Units.val_pow_eq_pow_val, map_pow]
        change (ι_alg ζE) ^ expOf 1 = 1
        rw [hι_ζ, ← hExpOf 1, Units.val_one, map_one]
      map_mul' := fun u v => by
        apply Units.ext
        apply ι_alg.injective
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
        change (ι_alg ζE) ^ expOf (u * v) = (ι_alg ζE) ^ expOf u * (ι_alg ζE) ^ expOf v
        rw [hι_ζ, ← hExpOf (u * v), ← hExpOf u, ← hExpOf v, Units.val_mul, map_mul] }
  have hι_χE : ∀ u : (ZMod q)ˣ, ι_alg (χE u : E) = χ (u : ZMod q) := by
    intro u
    change ι_alg (ζE ^ expOf u) = χ (u : ZMod q)
    rw [map_pow, hι_ζ, hExpOf u]
  have hχE_pow_m : ∀ u : (ZMod q)ˣ, (χE u : E) ^ m = 1 := by
    intro u
    change (ζE ^ expOf u) ^ m = 1
    rw [← pow_mul, mul_comm, pow_mul, hζE.pow_eq_one, one_pow]
  have hχE_int : ∀ u : (ZMod q)ˣ, IsIntegral ℤ (χE u : E) := fun u =>
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (NeZero.ne m), by simp [hχE_pow_m u]⟩
  have hχE_inf : ∀ (u : (ZMod q)ˣ) (j : InfinitePlace E), j (χE u : E) = 1 := by
    intro u j
    rw [← j.norm_embedding_eq]
    have hpow : ‖j.embedding (χE u : E)‖ ^ m = 1 := by
      rw [← norm_pow, ← map_pow, hχE_pow_m u, map_one, norm_one]
    have hpos : 0 < m := NeZero.pos m
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_lt_pow_left₀ hlt (norm_nonneg _) hpos.ne'
      simp at this; linarith
    · have := pow_lt_pow_left₀ hgt zero_le_one hpos.ne'
      simp at this; linarith
  -- Define continuous finite-order `ℓ`-adic Dirichlet character `χ_ℓ : GQ →* ℚ_[ℓ]ˣ`
  let χ_ℓ : GQ →* ℚ_[ℓ]ˣ :=
    ((Units.map loc_alg.toRingHom.toMonoidHom).comp χE).comp (New.cyclotomicCharMod New.Ω q)
  have hχ_ℓ_cont : Continuous χ_ℓ := by
    rw [continuous_def]
    intro U _
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hker_open : IsOpen ((New.cyclotomicCharMod (Γ := GQ) New.Ω q).ker : Set GQ) :=
      (New.isOpen_ker_cyclotomicCharMod (Ω := New.Ω) (Γ := GQ) (K := ℚ) (N := q)).out
    have hcoset_open : IsOpen ((x * ·) '' ((New.cyclotomicCharMod (Γ := GQ) New.Ω q).ker : Set GQ)) :=
      (isOpenMap_mul_left x) _ hker_open
    have hx_mem : x ∈ (x * ·) '' ((New.cyclotomicCharMod (Γ := GQ) New.Ω q).ker : Set GQ) :=
      ⟨1, Subgroup.one_mem _, mul_one x⟩
    refine Filter.mem_of_superset (hcoset_open.mem_nhds hx_mem) ?_
    rintro _ ⟨y, hy, rfl⟩
    simp only [Set.mem_preimage, χ_ℓ, MonoidHom.comp_apply, map_mul, MonoidHom.mem_ker.mp hy,
      map_one, mul_one]
    exact hx
  -- Step 3: Build induced `ℓ`-adic class function `c_padic : GQ → ℚ_[ℓ]` and `c : GQ → ℂ`
  let μ : Gal(New.Ω/QGauss) →* ℚ_[ℓ]ˣ := heckeAvatar h4 k
  have hμ_cont : Continuous μ := continuous_heckeAvatar h4 k
  let c0 : GQ → ℚ_[ℓ] := fun g =>
    if h : g ∈ HGauss then
      (μ (liftHGauss ⟨g, h⟩) : ℚ_[ℓ]) +
      (μ (liftHGauss ⟨tauQ * g * tauQ⁻¹, HGauss_normal.conj_mem g h tauQ⟩) : ℚ_[ℓ])
    else 0
  let c_padic : GQ → ℚ_[ℓ] := fun g => c0 g * (χ_ℓ g : ℚ_[ℓ])
  let c : GQ → ℂ := fun g => algebraMap ℚ_[ℓ] ℂ (c_padic g)
  have hc0_cont : Continuous c0 := by
    have hclopen : IsClopen (HGauss : Set GQ) :=
      ⟨Subgroup.isClosed_of_isOpen HGauss HGauss_isOpen, HGauss_isOpen⟩
    have hcont_on : ContinuousOn (fun g : GQ =>
        if h : g ∈ HGauss then
          (μ (liftHGauss ⟨g, h⟩) : ℚ_[ℓ]) +
          (μ (liftHGauss ⟨tauQ * g * tauQ⁻¹, HGauss_normal.conj_mem g h tauQ⟩) : ℚ_[ℓ])
        else 0) (HGauss : Set GQ) := by
      have h1 : Continuous (fun g : HGauss =>
          (μ (liftHGauss g) : ℚ_[ℓ]) +
          (μ (liftHGauss ⟨tauQ * g.1 * tauQ⁻¹, HGauss_normal.conj_mem g.1 g.2 tauQ⟩) : ℚ_[ℓ])) := by
        have ha : Continuous (fun g : HGauss => (μ (liftHGauss g) : ℚ_[ℓ])) :=
          Units.continuous_val.comp (hμ_cont.comp continuous_liftHGauss)
        have hconj : Continuous (fun g : HGauss =>
            (⟨tauQ * g.1 * tauQ⁻¹, HGauss_normal.conj_mem g.1 g.2 tauQ⟩ : HGauss)) :=
          ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
        have hb : Continuous (fun g : HGauss =>
            (μ (liftHGauss ⟨tauQ * g.1 * tauQ⁻¹, HGauss_normal.conj_mem g.1 g.2 tauQ⟩) : ℚ_[ℓ])) :=
          Units.continuous_val.comp (hμ_cont.comp (continuous_liftHGauss.comp hconj))
        exact ha.add hb
      rw [continuousOn_iff_continuous_domRestrict]
      refine h1.congr fun g => ?_
      change _ = c0 g.1
      dsimp only [c0]
      rw [dite_eq_left g.2]
    have hcont_off : ContinuousOn c0 (HGauss : Set GQ)ᶜ := by
      refine (continuousOn_const (c := (0 : ℚ_[ℓ]))).congr fun g hg => ?_
      have hg' : g ∉ HGauss := hg
      dsimp only [c0]
      rw [dite_eq_right hg']
    rw [← continuousOn_univ]
    have huniv : (Set.univ : Set GQ) = (HGauss : Set GQ) ∪ (HGauss : Set GQ)ᶜ := (Set.union_compl_self _).symm
    rw [huniv]
    exact ContinuousOn.union_of_isOpen hcont_on hcont_off hclopen.2 hclopen.1.isOpen_compl
  have hc_padic_cont : Continuous c_padic :=
    hc0_cont.mul (Units.continuous_val.comp hχ_ℓ_cont)
  -- Centrality of `c0` (hence `c_padic` and `c`)
  have hc0_central : ∀ g h : GQ, c0 (g * h) = c0 (h * g) :=
    fun g h => inducedHecke_central μ g h
  have hc_central : ∀ g h : GQ, c (g * h) = c (h * g) := by
    intro g h
    dsimp only [c, c_padic]
    rw [hc0_central g h, map_mul χ_ℓ, map_mul χ_ℓ, Units.val_mul, Units.val_mul, mul_comm (χ_ℓ g : ℚ_[ℓ])]
  -- Weak continuity of `c`
  have hc_weak : Weak ℓ c := by
    intro f
    have hf_eq : ∀ x : ℚ_[ℓ], f (algebraMap ℚ_[ℓ] ℂ x) = x * f 1 := by
      intro x
      have h := f.map_smul x (1 : ℂ)
      rw [Algebra.smul_def, mul_one] at h
      exact h
    simp only [c, hf_eq]
    exact hc_padic_cont.mul continuous_const
  -- Finite rank of `translates c` (at most 4 basis functions on the two cosets `HGauss`, `tauQ * HGauss`)
  have hc_rank : Module.Finite ℂ (CurveBSD.BSDSpec.Trace.translates c) := by
    let f1 : GQ → ℂ := fun g =>
      if h : g ∈ HGauss then algebraMap ℚ_[ℓ] ℂ ((μ (liftHGauss ⟨g, h⟩) : ℚ_[ℓ]) * (χ_ℓ g : ℚ_[ℓ])) else 0
    let f2 : GQ → ℂ := fun g =>
      if h : g ∈ HGauss then
        algebraMap ℚ_[ℓ] ℂ ((μ (liftHGauss ⟨tauQ * g * tauQ⁻¹, HGauss_normal.conj_mem g h tauQ⟩) : ℚ_[ℓ]) *
          (χ_ℓ g : ℚ_[ℓ]))
      else 0
    let f3 : GQ → ℂ := fun g =>
      if h : g ∈ HGauss then 0
      else algebraMap ℚ_[ℓ] ℂ ((μ (liftHGauss ⟨tauQ⁻¹ * g, HGauss_index_two g h⟩) : ℚ_[ℓ]) * (χ_ℓ g : ℚ_[ℓ]))
    let f4 : GQ → ℂ := fun g =>
      if h : g ∈ HGauss then 0
      else algebraMap ℚ_[ℓ] ℂ
        ((μ (liftHGauss ⟨tauQ * (tauQ⁻¹ * g) * tauQ⁻¹, HGauss_normal.conj_mem _ (HGauss_index_two g h) tauQ⟩) : ℚ_[ℓ]) *
          (χ_ℓ g : ℚ_[ℓ]))
    let S : Submodule ℂ (GQ → ℂ) := Submodule.span ℂ ({f1, f2, f3, f4} : Set (GQ → ℂ))
    have hS_fin : Module.Finite ℂ S :=
      FiniteDimensional.span_of_finite ℂ (Set.toFinite ({f1, f2, f3, f4} : Set (GQ → ℂ)))
    have hle : CurveBSD.BSDSpec.Trace.translates c ≤ S := by
      rw [CurveBSD.BSDSpec.Trace.translates, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ HGauss
      · let a1 : ℂ := algebraMap ℚ_[ℓ] ℂ ((μ (liftHGauss ⟨x, hx⟩) : ℚ_[ℓ]) * (χ_ℓ x : ℚ_[ℓ]))
        let a2 : ℂ := algebraMap ℚ_[ℓ] ℂ
          ((μ (liftHGauss ⟨tauQ * x * tauQ⁻¹, HGauss_normal.conj_mem x hx tauQ⟩) : ℚ_[ℓ]) * (χ_ℓ x : ℚ_[ℓ]))
        have heq : (fun g => c (x * g)) = a1 • f1 + a2 • f2 := by
          funext g
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f1, f2, c, c_padic, c0, a1, a2]
          by_cases hg : g ∈ HGauss
          · have hxg : x * g ∈ HGauss := HGauss.mul_mem hx hg
            rw [dite_eq_left hxg, dite_eq_left hg, dite_eq_left hg]
            have hm1 : (⟨x * g, hxg⟩ : HGauss) = ⟨x, hx⟩ * ⟨g, hg⟩ := rfl
            have hm2 : (⟨tauQ * (x * g) * tauQ⁻¹, HGauss_normal.conj_mem _ hxg tauQ⟩ : HGauss) =
                ⟨tauQ * x * tauQ⁻¹, HGauss_normal.conj_mem _ hx tauQ⟩ *
                ⟨tauQ * g * tauQ⁻¹, HGauss_normal.conj_mem _ hg tauQ⟩ := by
              apply Subtype.ext; change _ = (tauQ * x * tauQ⁻¹) * (tauQ * g * tauQ⁻¹); group
            simp only [hm1, hm2, map_mul, Units.val_mul, map_add]
            ring
          · have hxg : x * g ∉ HGauss := fun h => hg ((HGauss.mul_mem_cancel_left hx).mp h)
            rw [dite_eq_right hxg, dite_eq_right hg, dite_eq_right hg]; simp
        change (fun g => c (x * g)) ∈ S
        rw [heq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · have htx : x * tauQ ∈ HGauss := by
          have := HGauss_index_two x hx
          have htsq := tauQ_sq_mem_HGauss
          have h1 : (tauQ * tauQ) * (tauQ⁻¹ * x) ∈ HGauss := HGauss.mul_mem htsq this
          have h2 : tauQ * (tauQ⁻¹ * x) * tauQ ∈ HGauss := by
            have := HGauss_normal.conj_mem _ (HGauss.mul_mem this htsq) tauQ
            convert this using 1; group
          convert h2 using 1; group
        let a3 : ℂ := algebraMap ℚ_[ℓ] ℂ ((μ (liftHGauss ⟨x * tauQ, htx⟩) : ℚ_[ℓ]) * (χ_ℓ x : ℚ_[ℓ]))
        let a4 : ℂ := algebraMap ℚ_[ℓ] ℂ
          ((μ (liftHGauss ⟨tauQ * (x * tauQ) * tauQ⁻¹, HGauss_normal.conj_mem _ htx tauQ⟩) : ℚ_[ℓ]) *
            (χ_ℓ x : ℚ_[ℓ]))
        have heq : (fun g => c (x * g)) = a3 • f3 + a4 • f4 := by
          funext g
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f3, f4, c, c_padic, c0, a3, a4]
          by_cases hg : g ∈ HGauss
          · have hxg : x * g ∉ HGauss := fun h => hx ((HGauss.mul_mem_cancel_right hg).mp h)
            rw [dite_eq_right hxg, dite_eq_left hg, dite_eq_left hg]; simp
          · have htg : tauQ⁻¹ * g ∈ HGauss := HGauss_index_two g hg
            have hxg : x * g ∈ HGauss := by
              have h1 := HGauss.mul_mem htx htg
              convert h1 using 1; group
            rw [dite_eq_left hxg, dite_eq_right hg, dite_eq_right hg]
            have hm1 : (⟨x * g, hxg⟩ : HGauss) = ⟨x * tauQ, htx⟩ * ⟨tauQ⁻¹ * g, htg⟩ := by
              apply Subtype.ext; change x * g = (x * tauQ) * (tauQ⁻¹ * g); group
            have hm2 : (⟨tauQ * (x * g) * tauQ⁻¹, HGauss_normal.conj_mem _ hxg tauQ⟩ : HGauss) =
                ⟨tauQ * (x * tauQ) * tauQ⁻¹, HGauss_normal.conj_mem _ htx tauQ⟩ *
                ⟨tauQ * (tauQ⁻¹ * g) * tauQ⁻¹, HGauss_normal.conj_mem _ htg tauQ⟩ := by
              apply Subtype.ext
              change tauQ * (x * g) * tauQ⁻¹ =
                (tauQ * (x * tauQ) * tauQ⁻¹) * (tauQ * (tauQ⁻¹ * g) * tauQ⁻¹)
              group
            simp only [hm1, hm2, map_mul, Units.val_mul, map_add]
            ring
        change (fun g => c (x * g)) ∈ S
        rw [heq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    exact Submodule.finiteDimensional_of_le hle
  -- Exclusion of `(cyclo ℚ ℓ) ^ n` via Dedekind linear independence + split prime `p ≡ 1 (mod 4 q)`
  have hc_excludes : ∀ n : ℕ, (⇑(cyclo ℚ ℓ) : GQ → ℂ) ^ n ∉ CurveBSD.BSDSpec.Trace.translates c := by
    intro n hmem
    -- Express `(cyclo ℚ ℓ)^n` as `algebraMap ℚ_[ℓ] ℂ ∘ (eps ℓ ^ n)`
    let eps : GQ →* ℚ_[ℓ] :=
      (algebraMap ℤ_[ℓ] ℚ_[ℓ]).toMonoidHom.comp
        ((Units.coeHom ℤ_[ℓ]).comp
          ((cyclotomicCharacter (AlgebraicClosure ℚ) ℓ.val).comp
            (MulSemiringAction.toRingAut (Galois ℚ) (AlgebraicClosure ℚ))))
    have hcyc_eq : (⇑(cyclo ℚ ℓ) : GQ → ℂ) ^ n = fun g => algebraMap ℚ_[ℓ] ℂ ((eps g) ^ n) := by
      funext g
      rw [Pi.pow_apply, map_pow]
      rfl
    rw [hcyc_eq] at hmem
    have hdesc := descend_translates (fun g => (eps g) ^ n) c_padic hmem
    -- Restrict to `U := HGauss ⊓ χ_ℓ.ker`
    let U : Subgroup GQ := HGauss ⊓ χ_ℓ.ker
    let res : (GQ → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] (U → ℚ_[ℓ]) :=
      { toFun := fun f u => f u.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let ψ₀ : U →* ℚ_[ℓ] := (eps.comp U.subtype) ^ n
    let ψ₁ : U →* ℚ_[ℓ] :=
      { toFun := fun u => (μ (liftHGauss ⟨u.1, u.2.1⟩) : ℚ_[ℓ])
        map_one' := by
          change (μ (liftHGauss (1 : HGauss)) : ℚ_[ℓ]) = 1
          rw [map_one, map_one, Units.val_one]
        map_mul' := fun u v => by
          have hm : (⟨(u * v).1, (u * v).2.1⟩ : HGauss) = ⟨u.1, u.2.1⟩ * ⟨v.1, v.2.1⟩ := rfl
          rw [hm, map_mul, map_mul, Units.val_mul] }
    let ψ₂ : U →* ℚ_[ℓ] :=
      { toFun := fun u => (μ (liftHGauss ⟨tauQ * u.1 * tauQ⁻¹, HGauss_normal.conj_mem _ u.2.1 tauQ⟩) : ℚ_[ℓ])
        map_one' := by
          have h1 : (⟨tauQ * (1 : GQ) * tauQ⁻¹, HGauss_normal.conj_mem _ (1 : U).2.1 tauQ⟩ : HGauss) = 1 := by
            apply Subtype.ext; change tauQ * 1 * tauQ⁻¹ = 1; group
          change (μ (liftHGauss ⟨tauQ * (1 : GQ) * tauQ⁻¹, _⟩) : ℚ_[ℓ]) = 1
          rw [h1, map_one, map_one, Units.val_one]
        map_mul' := fun u v => by
          have hm : (⟨tauQ * (u * v).1 * tauQ⁻¹, HGauss_normal.conj_mem _ (u * v).2.1 tauQ⟩ : HGauss) =
              ⟨tauQ * u.1 * tauQ⁻¹, HGauss_normal.conj_mem _ u.2.1 tauQ⟩ *
              ⟨tauQ * v.1 * tauQ⁻¹, HGauss_normal.conj_mem _ v.2.1 tauQ⟩ := by
            apply Subtype.ext; change tauQ * (u.1 * v.1) * tauQ⁻¹ = (tauQ * u.1 * tauQ⁻¹) * (tauQ * v.1 * tauQ⁻¹); group
          rw [hm, map_mul, map_mul, Units.val_mul] }
    have hres_le : (Submodule.span ℚ_[ℓ] (Set.range (fun x h => c_padic (x * h)))).map res ≤
        Submodule.span ℚ_[ℓ] ({(ψ₁ : U → ℚ_[ℓ]), (ψ₂ : U → ℚ_[ℓ])} : Set (U → ℚ_[ℓ])) := by
      rw [Submodule.map_span_le]
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ HGauss
      · let b1 : ℚ_[ℓ] := (μ (liftHGauss ⟨x, hx⟩) : ℚ_[ℓ]) * (χ_ℓ x : ℚ_[ℓ])
        let b2 : ℚ_[ℓ] := (μ (liftHGauss ⟨tauQ * x * tauQ⁻¹, HGauss_normal.conj_mem _ hx tauQ⟩) : ℚ_[ℓ]) * (χ_ℓ x : ℚ_[ℓ])
        have heq : res (fun h => c_padic (x * h)) = b1 • (ψ₁ : U → ℚ_[ℓ]) + b2 • (ψ₂ : U → ℚ_[ℓ]) := by
          funext u
          simp only [res, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            c_padic, c0, b1, b2, ψ₁, ψ₂, MonoidHom.coe_mk, OneHom.coe_mk]
          have hxu : x * u.1 ∈ HGauss := HGauss.mul_mem hx u.2.1
          rw [dite_eq_left hxu]
          have hχu : χ_ℓ u.1 = 1 := u.2.2
          have hm1 : (⟨x * u.1, hxu⟩ : HGauss) = ⟨x, hx⟩ * ⟨u.1, u.2.1⟩ := rfl
          have hm2 : (⟨tauQ * (x * u.1) * tauQ⁻¹, HGauss_normal.conj_mem _ hxu tauQ⟩ : HGauss) =
              ⟨tauQ * x * tauQ⁻¹, HGauss_normal.conj_mem _ hx tauQ⟩ *
              ⟨tauQ * u.1 * tauQ⁻¹, HGauss_normal.conj_mem _ u.2.1 tauQ⟩ := by
            apply Subtype.ext; change _ = (tauQ * x * tauQ⁻¹) * (tauQ * u.1 * tauQ⁻¹); group
          rw [hm1, hm2, map_mul, map_mul, map_mul, map_mul, map_mul χ_ℓ, hχu, mul_one,
            Units.val_mul, Units.val_mul]
          ring
        rw [heq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · have hzero : res (fun h => c_padic (x * h)) = 0 := by
          funext u
          simp only [res, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, c_padic, c0]
          have hxu : x * u.1 ∉ HGauss := fun h => hx ((HGauss.mul_mem_cancel_right u.2.1).mp h)
          rw [dite_eq_right hxu, zero_mul]
        rw [hzero]
        exact Submodule.zero_mem _
    have hψ0_mem : (ψ₀ : U → ℚ_[ℓ]) ∈
        Submodule.span ℚ_[ℓ] ({(ψ₁ : U → ℚ_[ℓ]), (ψ₂ : U → ℚ_[ℓ])} : Set (U → ℚ_[ℓ])) := by
      have h1 : res (fun g => (eps g) ^ n) ∈
          (Submodule.span ℚ_[ℓ] (Set.range (fun x h => c_padic (x * h)))).map res :=
        Submodule.mem_map_of_mem hdesc
      exact hres_le h1
    -- By Dedekind linear independence of `MonoidHom`, `ψ₀ = ψ₁` or `ψ₀ = ψ₂`!
    have heq_char : ψ₀ = ψ₁ ∨ ψ₀ = ψ₂ := by
      by_contra hne
      push Not at hne
      have hli := linearIndependent_monoidHom U ℚ_[ℓ]
      have hnotmem := hli.notMem_span_image (s := ({ψ₀}ᶜ : Set (U →* ℚ_[ℓ]))) (x := ψ₀) (by simp)
      apply hnotmem
      refine Submodule.span_mono ?_ hψ0_mem
      rintro _ (rfl | rfl)
      · exact ⟨ψ₁, hne.1.symm, rfl⟩
      · exact ⟨ψ₂, hne.2.symm, rfl⟩
    -- Pick a split prime `p > max 4 (max q ℓ)` with `p ≡ 1 (mod 4 * q)`
    have h4q_ne : 4 * q ≠ 0 := by have := NeZero.pos q; omega
    obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (max 4 (max q ℓ.val)) h4q_ne (Nat.coprime_one_left (4 * q))
    have hp_mod4 : p % 4 = 1 := by
      rw [Nat.ModEq] at hp_mod
      have h1 : 1 % (4 * q) = 1 := Nat.mod_eq_of_lt (by have := NeZero.pos q; omega)
      rw [h1] at hp_mod
      have : p % (4 * q) = 1 := hp_mod
      have hdvd : 4 ∣ 4 * q := dvd_mul_right 4 q
      have := Nat.mod_mod_of_dvd p hdvd
      omega
    have hp_modq : (p : ZMod q) = 1 := by
      rw [Nat.ModEq] at hp_mod
      have h1 : 1 % (4 * q) = 1 := Nat.mod_eq_of_lt (by have := NeZero.pos q; omega)
      rw [h1] at hp_mod
      have hdiv : q ∣ p - 1 := by
        have hd : q ∣ 4 * q := dvd_mul_left q 4
        have : p % q = 1 % q := by
          rw [← Nat.mod_mod_of_dvd p hd, hp_mod]
        have hp1 : 1 ≤ p := hp_prime.one_lt.le
        exact (Nat.modEq_iff_dvd' hp1).mp this.symm
      rcases hdiv with ⟨t, ht⟩
      have hpeq : p = 1 + q * t := by have := hp_prime.one_lt; omega
      rw [hpeq, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    have hpℓ : p ≠ ℓ.val := by omega
    have hcop_p4 : Nat.Coprime 4 p := by
      rw [Nat.coprime_comm]
      exact hp_prime.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega
    have hcop_pq : Nat.Coprime q p := by
      rw [Nat.coprime_comm]
      exact hp_prime.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd (NeZero.pos q) h; omega
    -- Take `v : (standard ℚ).V` corresponding to `p` and `g := (standard ℚ).frob v`
    let v : (standard ℚ).V := ⟨p, hp_prime⟩
    have hv_p : ((standard ℚ).p v).val = p := std_p_val_eq v
    let g : GQ := (standard ℚ).frob v
    let A : New.ClosurePlace := locOfProlong ((standard ℚ).prolong v)
    have hAp : A.valuation (p : New.Ω) < 1 := loc_val_prime_lt_one ⟨p, hp_prime⟩
      (by rw [← (standard ℚ).q_eq, std_q_eq_p, hv_p]) ((standard ℚ).prolong v)
    have hg_frob : New.IsFrob A p g := by
      have h := loc_isFrob ((standard ℚ).arithmetic v)
      rwa [← (standard ℚ).q_eq, std_q_eq_p, hv_p] at h
    have hA4 : A.valuation (4 : New.Ω) = 1 :=
      loc_val_nat_eq_one_of_coprime ⟨p, hp_prime⟩
        (by rw [← (standard ℚ).q_eq, std_q_eq_p, hv_p]) ((standard ℚ).prolong v) hcop_p4
    have hAq : A.valuation (q : New.Ω) = 1 :=
      loc_val_nat_eq_one_of_coprime ⟨p, hp_prime⟩
        (by rw [← (standard ℚ).q_eq, std_q_eq_p, hv_p]) ((standard ℚ).prolong v) hcop_pq
    have hg_H : g ∈ HGauss := by
      rw [HGauss, MonoidHom.mem_ker]
      apply Units.ext
      rw [Units.val_one, hg_frob.cyclotomicCharMod_eq hA4]
      have : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
      rw [this, hp_mod4]; rfl
    have hg_ker : g ∈ χ_ℓ.ker := by
      rw [MonoidHom.mem_ker]
      have hcq : New.cyclotomicCharMod New.Ω q g = 1 := by
        apply Units.ext
        rw [Units.val_one, hg_frob.cyclotomicCharMod_eq hAq, hp_modq]
      change Units.map loc_alg.toRingHom.toMonoidHom (χE (New.cyclotomicCharMod New.Ω q g)) = 1
      rw [hcq, map_one, map_one]
    let u : U := ⟨g, hg_H, hg_ker⟩
    -- Compute `ψ₀ u = (p : ℚ_[ℓ])^n`
    have hψ0_u : ψ₀ u = (p : ℚ_[ℓ]) ^ n := by
      have hcf : cyclo ℚ ℓ g = (p : ℂ) := by
        have h := CurveBSD.BSDSpec.Trace.cyclo_frob (K := ℚ) (ℓ := ℓ) v (by
          intro heq; exact hpℓ (hv_p.symm.trans (congrArg Subtype.val heq)))
        have hqv : (standard ℚ).q v = p := (std_q_eq_p v).trans hv_p
        change (cyclo ℚ ℓ) g = (((standard ℚ).q v : ℕ) : ℂ) at h
        rw [hqv] at h
        exact h
      have heps_g : eps g = (p : ℚ_[ℓ]) := by
        apply (algebraMap ℚ_[ℓ] ℂ).injective
        change cyclo ℚ ℓ g = algebraMap ℚ_[ℓ] ℂ (p : ℚ_[ℓ])
        rw [hcf, map_natCast]
      change (eps g) ^ n = (p : ℚ_[ℓ]) ^ n
      rw [heps_g]
    -- Compute `ψ₁ u` and `ψ₂ u` via `heckeAvatar_frob_split`
    have hg_frob_K : New.IsFrob A p (liftHGauss ⟨g, hg_H⟩) := by
      refine ⟨?_, ?_⟩
      · rw [New.mem_decompGroup_iff]; intro x; rw [liftHGauss_smul]; exact (New.mem_decompGroup_iff.mp hg_frob.1) x
      · intro x hx; rw [liftHGauss_smul]; exact hg_frob.2 x hx
    have hgtau_frob_K : New.IsFrob (tauQ • A) p
        (liftHGauss ⟨tauQ * g * tauQ⁻¹, HGauss_normal.conj_mem g hg_H tauQ⟩) := by
      have h1 : New.IsFrob (tauQ • A) p (tauQ * g * tauQ⁻¹) := hg_frob.conj tauQ
      refine ⟨?_, ?_⟩
      · rw [New.mem_decompGroup_iff]; intro x; rw [liftHGauss_smul]; exact (New.mem_decompGroup_iff.mp h1.1) x
      · intro x hx; rw [liftHGauss_smul]; exact h1.2 x hx
    have htauAp : (tauQ • A).valuation (p : New.Ω) < 1 := by
      rw [closurePlace_smul_lt_one]
      have hfixp : tauQ⁻¹ • (p : New.Ω) = (p : New.Ω) := map_natCast (tauQ⁻¹ : New.Ω ≃ₐ[ℚ] New.Ω) p
      rwa [hfixp]
    have hsp1 := heckeAvatar_frob_split h4 k hp_prime hp_mod4 hpℓ hAp hg_frob_K
    have hsp2 := heckeAvatar_frob_split h4 k hp_prime hp_mod4 hpℓ htauAp hgtau_frob_K
    -- In all cases, `(p : ℚ_[ℓ]) ^ n = padicEmb h4 (π : QGauss) ^ (8 * k)` for `π = a ± bi`
    set a0 := splitLegA p
    set b0 := splitLegB p
    have hcontra : ∀ (z : GaussianInt), (z = ⟨(a0 : ℤ), (b0 : ℤ)⟩ ∨ z = ⟨(a0 : ℤ), -(b0 : ℤ)⟩) →
        (p : ℚ_[ℓ]) ^ n = padicEmb h4 (gaussIntToQGauss z) ^ (8 * k) → False :=
      fun z hz heq => split_pow_ne_prime_pow h4 hp_prime hp_mod4 hk z hz heq
    rcases heq_char with h1 | h2
    · have hu_eq : ψ₀ u = ψ₁ u := congrArg (fun f : U →* ℚ_[ℓ] => f u) h1
      rw [hψ0_u] at hu_eq
      rcases hsp1 with ⟨_, hv⟩ | ⟨_, hv⟩
      · exact hcontra ⟨(a0 : ℤ), (b0 : ℤ)⟩ (Or.inl rfl) (hu_eq.trans hv)
      · exact hcontra ⟨(a0 : ℤ), -(b0 : ℤ)⟩ (Or.inr rfl) (hu_eq.trans hv)
    · have hu_eq : ψ₀ u = ψ₂ u := congrArg (fun f : U →* ℚ_[ℓ] => f u) h2
      rw [hψ0_u] at hu_eq
      rcases hsp2 with ⟨_, hv⟩ | ⟨_, hv⟩
      · exact hcontra ⟨(a0 : ℤ), (b0 : ℤ)⟩ (Or.inl rfl) (hu_eq.trans hv)
      · exact hcontra ⟨(a0 : ℤ), -(b0 : ℤ)⟩ (Or.inr rfl) (hu_eq.trans hv)
  -- Step 4: Assemble `Template ℓ GQ E` and `Run (standard ℚ) T`
  let T : Template ℓ GQ E :=
    { c := c
      χ := cyclo ℚ ℓ
      ι := ι_alg.toRingHom
      ιℓ := (algebraMap ℚ_[ℓ] ℂ).comp loc_alg.toRingHom
      α := fun _ => ((4 * k : ℕ) : ℝ)
      bound := 2
      central := hc_central
      weak := hc_weak
      rank_finite := hc_rank
      excludes := hc_excludes
      nonneg := fun _ => Nat.cast_nonneg _
      bound_nonneg := by positivity }
  let P₀ : ℕ := max 4 (max q ℓ.val) + 1
  let bad : Finset (standard ℚ).V :=
    (Finset.range P₀).preimage (fun v : (standard ℚ).V => ((standard ℚ).p v).val)
      (fun v₁ _ v₂ _ h => std_p_inj (Subtype.ext h))
  have hmem_bad : ∀ v : (standard ℚ).V, v ∉ bad ↔ P₀ ≤ ((standard ℚ).p v).val := by
    intro v
    constructor
    · intro h
      by_contra hlt
      exact h (Finset.mem_preimage.mpr (Finset.mem_range.mpr (not_le.mp hlt)))
    · intro hge hmem
      exact (not_lt.mpr hge) (Finset.mem_range.mp (Finset.mem_preimage.mp hmem))
  -- Define `val v : 𝓞 E`
  let valFn : (standard ℚ).V → 𝓞 E := fun v =>
    let p := ((standard ℚ).p v).val
    if h : P₀ ≤ p ∧ p % 4 = 1 then
      have hp_cop : Nat.Coprime p q := by
        have hp_gt_q : q < p := by omega
        exact ((standard ℚ).p v).prop.coprime_iff_not_dvd.mpr fun hdvd =>
          Nat.not_lt_of_ge (Nat.le_of_dvd (NeZero.pos q) hdvd) hp_gt_q
      let uq : (ZMod q)ˣ := (ZMod.isUnit_iff_coprime p q).mpr hp_cop |>.unit
      ((splitPowerSum (splitLegA p) (splitLegB p) k : ℤ) : 𝓞 E) * ⟨(χE uq : E), hχE_int uq⟩
    else 0
  have hr_small : ∀ v ∉ bad, (standard ℚ).p v ≠ ℓ := by
    intro v hv heq
    have hge : P₀ ≤ ((standard ℚ).p v).val := (hmem_bad v).mp hv
    rw [heq] at hge
    dsimp only [P₀] at hge
    omega
  have hr_unram : ∀ v ∉ bad, ∀ (i : GQ), i ∈ (standard ℚ).inertia v → ∀ g : GQ, c (i * g) = c g := by
    intro v hv i hi g
    have hp_ge : P₀ ≤ ((standard ℚ).p v).val := (hmem_bad v).mp hv
    set p := ((standard ℚ).p v).val
    have : Fact p.Prime := ⟨((standard ℚ).p v).prop⟩
    have hp_prime : p.Prime := ((standard ℚ).p v).prop
    have hpℓ : p ≠ ℓ.val := by dsimp only [P₀] at hp_ge; omega
    have hcop_4p : Nat.Coprime 4 p := by
      rw [Nat.coprime_comm]
      exact hp_prime.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd (by norm_num) h; dsimp only [P₀] at hp_ge; omega
    have hcop_qp : Nat.Coprime q p := by
      rw [Nat.coprime_comm]
      exact hp_prime.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd (NeZero.pos q) h; dsimp only [P₀] at hp_ge; omega
    let A : New.ClosurePlace := locOfProlong ((standard ℚ).prolong v)
    have hAp : A.valuation (p : New.Ω) < 1 := loc_val_prime_lt_one ((standard ℚ).p v)
      (by rw [← (standard ℚ).q_eq]; exact (standard ℚ).p_dvd v) ((standard ℚ).prolong v)
    have hA4 : A.valuation (4 : New.Ω) = 1 := loc_val_nat_eq_one_of_coprime ((standard ℚ).p v)
      (by rw [← (standard ℚ).q_eq]; exact (standard ℚ).p_dvd v) ((standard ℚ).prolong v) hcop_4p
    have hAq : A.valuation (q : New.Ω) = 1 := loc_val_nat_eq_one_of_coprime ((standard ℚ).p v)
      (by rw [← (standard ℚ).q_eq]; exact (standard ℚ).p_dvd v) ((standard ℚ).prolong v) hcop_qp
    have hi_in : i ∈ New.inertiaGroup GQ A := loc_inertia (((standard ℚ).mem_inertia v i).mp hi)
    have hi_H : i ∈ HGauss := by
      rw [HGauss, MonoidHom.mem_ker]
      exact New.cyclotomicCharMod_eq_one_of_mem_inertiaGroup hi_in hA4
    have hi_χ : χ_ℓ i = 1 := by
      change Units.map loc_alg.toRingHom.toMonoidHom (χE (New.cyclotomicCharMod New.Ω q i)) = 1
      rw [New.cyclotomicCharMod_eq_one_of_mem_inertiaGroup hi_in hAq, map_one, map_one]
    have hi_in_K : liftHGauss ⟨i, hi_H⟩ ∈ New.inertiaGroup Gal(New.Ω/QGauss) A := by
      rw [New.mem_inertiaGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [New.mem_decompGroup_iff]; intro x; rw [liftHGauss_smul]; exact (New.mem_decompGroup_iff.mp hi_in.1) x
      · intro x hx; rw [liftHGauss_smul]; exact (New.mem_inertiaGroup_iff.mp hi_in).2 x hx
    have hμ_i : μ (liftHGauss ⟨i, hi_H⟩) = 1 := heckeAvatar_inertia_eq_one h4 k hpℓ hAp hi_in_K
    have hitau_in_K : liftHGauss ⟨tauQ * i * tauQ⁻¹, HGauss_normal.conj_mem i hi_H tauQ⟩ ∈
        New.inertiaGroup Gal(New.Ω/QGauss) (tauQ • A) := by
      have h1 : tauQ * i * tauQ⁻¹ ∈ New.inertiaGroup GQ (tauQ • A) := hi_in.conj tauQ
      rw [New.mem_inertiaGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [New.mem_decompGroup_iff]; intro x; rw [liftHGauss_smul]; exact (New.mem_decompGroup_iff.mp h1.1) x
      · intro x hx; rw [liftHGauss_smul]; exact (New.mem_inertiaGroup_iff.mp h1).2 x hx
    have htauAp : (tauQ • A).valuation (p : New.Ω) < 1 := by
      rw [closurePlace_smul_lt_one]
      have hfixp : tauQ⁻¹ • (p : New.Ω) = (p : New.Ω) := map_natCast (tauQ⁻¹ : New.Ω ≃ₐ[ℚ] New.Ω) p
      rwa [hfixp]
    have hμ_itau : μ (liftHGauss ⟨tauQ * i * tauQ⁻¹, HGauss_normal.conj_mem i hi_H tauQ⟩) = 1 :=
      heckeAvatar_inertia_eq_one h4 k hpℓ htauAp hitau_in_K
    dsimp only [c, c_padic]
    rw [map_mul χ_ℓ, hi_χ, one_mul]
    congr 2
    dsimp only [c0]
    by_cases hg : g ∈ HGauss
    · have hig : i * g ∈ HGauss := HGauss.mul_mem hi_H hg
      rw [dite_eq_left hig, dite_eq_left hg]
      have hm1 : (⟨i * g, hig⟩ : HGauss) = ⟨i, hi_H⟩ * ⟨g, hg⟩ := rfl
      have hm2 : (⟨tauQ * (i * g) * tauQ⁻¹, HGauss_normal.conj_mem _ hig tauQ⟩ : HGauss) =
          ⟨tauQ * i * tauQ⁻¹, HGauss_normal.conj_mem _ hi_H tauQ⟩ *
          ⟨tauQ * g * tauQ⁻¹, HGauss_normal.conj_mem _ hg tauQ⟩ := by
        apply Subtype.ext; change _ = (tauQ * i * tauQ⁻¹) * (tauQ * g * tauQ⁻¹); group
      rw [hm1, hm2, map_mul, map_mul, map_mul, map_mul, hμ_i, hμ_itau, one_mul, one_mul]
    · have hig : i * g ∉ HGauss := fun h => hg ((HGauss.mul_mem_cancel_left hi_H).mp h)
      rw [dite_eq_right hig, dite_eq_right hg]
  have hr_frob : ∀ v ∉ bad, T.ιℓ (valFn v : E) = T.c ((standard ℚ).frob v) := by
    intro v hv
    have hp_ge : P₀ ≤ ((standard ℚ).p v).val := (hmem_bad v).mp hv
    set p := ((standard ℚ).p v).val
    have hp_prime : p.Prime := ((standard ℚ).p v).prop
    have hpℓ : p ≠ ℓ.val := by dsimp only [P₀] at hp_ge; omega
    have hcop_4p : Nat.Coprime 4 p := by
      rw [Nat.coprime_comm]
      exact hp_prime.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd (by norm_num) h; dsimp only [P₀] at hp_ge; omega
    have hcop_qp : Nat.Coprime q p := by
      rw [Nat.coprime_comm]
      exact hp_prime.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd (NeZero.pos q) h; dsimp only [P₀] at hp_ge; omega
    let A : New.ClosurePlace := locOfProlong ((standard ℚ).prolong v)
    let g : GQ := (standard ℚ).frob v
    have hAp : A.valuation (p : New.Ω) < 1 := loc_val_prime_lt_one ((standard ℚ).p v)
      (by rw [← (standard ℚ).q_eq]; exact (standard ℚ).p_dvd v) ((standard ℚ).prolong v)
    have hg_frob : New.IsFrob A p g := by
      have h := loc_isFrob ((standard ℚ).arithmetic v)
      rwa [← (standard ℚ).q_eq, std_q_eq_p] at h
    have hA4 : A.valuation (4 : New.Ω) = 1 := loc_val_nat_eq_one_of_coprime ((standard ℚ).p v)
      (by rw [← (standard ℚ).q_eq]; exact (standard ℚ).p_dvd v) ((standard ℚ).prolong v) hcop_4p
    have hAq : A.valuation (q : New.Ω) = 1 := loc_val_nat_eq_one_of_coprime ((standard ℚ).p v)
      (by rw [← (standard ℚ).q_eq]; exact (standard ℚ).p_dvd v) ((standard ℚ).prolong v) hcop_qp
    change algebraMap ℚ_[ℓ] ℂ (loc_alg (valFn v : E)) = algebraMap ℚ_[ℓ] ℂ (c_padic g)
    congr 1
    by_cases hmod : p % 4 = 1
    · have hg_H : g ∈ HGauss := by
        rw [HGauss, MonoidHom.mem_ker]
        apply Units.ext
        rw [Units.val_one, hg_frob.cyclotomicCharMod_eq hA4]
        have : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod p 4).symm
        rw [this, hmod]; rfl
      have hcq_eq : (New.cyclotomicCharMod New.Ω q g : ZMod q) = (p : ZMod q) :=
        hg_frob.cyclotomicCharMod_eq hAq
      -- Evaluate `c0 g = (splitPowerSum a b k : ℚ_[ℓ])`
      have hg_frob_K : New.IsFrob A p (liftHGauss ⟨g, hg_H⟩) := by
        refine ⟨?_, ?_⟩
        · rw [New.mem_decompGroup_iff]; intro x; rw [liftHGauss_smul]; exact (New.mem_decompGroup_iff.mp hg_frob.1) x
        · intro x hx; rw [liftHGauss_smul]; exact hg_frob.2 x hx
      have hgtau_frob_K : New.IsFrob (tauQ • A) p
          (liftHGauss ⟨tauQ * g * tauQ⁻¹, HGauss_normal.conj_mem g hg_H tauQ⟩) := by
        have h1 : New.IsFrob (tauQ • A) p (tauQ * g * tauQ⁻¹) := hg_frob.conj tauQ
        refine ⟨?_, ?_⟩
        · rw [New.mem_decompGroup_iff]; intro x; rw [liftHGauss_smul]; exact (New.mem_decompGroup_iff.mp h1.1) x
        · intro x hx; rw [liftHGauss_smul]; exact h1.2 x hx
      have htauAp : (tauQ • A).valuation (p : New.Ω) < 1 := by
        rw [closurePlace_smul_lt_one]
        have hfixp : tauQ⁻¹ • (p : New.Ω) = (p : New.Ω) := map_natCast (tauQ⁻¹ : New.Ω ≃ₐ[ℚ] New.Ω) p
        rwa [hfixp]
      set a0 := splitLegA p
      set b0 := splitLegB p
      set π₁ : 𝓞 QGauss := gaussIntEquiv ⟨(a0 : ℤ), (b0 : ℤ)⟩
      set π₂ : 𝓞 QGauss := gaussIntEquiv ⟨(a0 : ℤ), -(b0 : ℤ)⟩
      obtain ⟨htau_π1, htau_π2⟩ := tauQ_inv_smul_splitLegs a0 b0
      have hnot_both_A : ¬ (A.valuation ((π₁ : QGauss) : New.Ω) < 1 ∧ A.valuation ((π₂ : QGauss) : New.Ω) < 1) :=
        splitLegs_not_both_val_lt_one v (by dsimp only [P₀] at hp_ge; omega) hmod
      have hsp1 := heckeAvatar_frob_split h4 k hp_prime hmod hpℓ hAp hg_frob_K
      have hsp2 := heckeAvatar_frob_split h4 k hp_prime hmod hpℓ htauAp hgtau_frob_K
      have hc0_eq : c0 g = (splitPowerSum (a0 : ℤ) (b0 : ℤ) k : ℚ_[ℓ]) := by
        dsimp only [c0]
        rw [dite_eq_left hg_H]
        have hmap := map_splitPowerSum ((padicEmb h4).comp gaussIntToQGauss) (a0 : ℤ) (b0 : ℤ) k
        simp only [RingHom.comp_apply] at hmap
        change (μ (liftHGauss ⟨g, hg_H⟩) : ℚ_[ℓ]) +
          (μ (liftHGauss ⟨tauQ * g * tauQ⁻¹, HGauss_normal.conj_mem g hg_H tauQ⟩) : ℚ_[ℓ]) = _
        rcases hsp1 with ⟨hA1, hμ1⟩ | ⟨hA2, hμ2⟩
        · rcases hsp2 with ⟨htA1, hμ1'⟩ | ⟨htA2, hμ2'⟩
          · rw [closurePlace_smul_lt_one, htau_π1] at htA1
            exact absurd ⟨hA1, htA1⟩ hnot_both_A
          · rw [hμ1, hμ2']; exact hmap
        · rcases hsp2 with ⟨htA1, hμ1'⟩ | ⟨htA2, hμ2'⟩
          · rw [hμ2, hμ1', add_comm]; exact hmap
          · rw [closurePlace_smul_lt_one, htau_π2] at htA2
            exact absurd ⟨htA2, hA2⟩ hnot_both_A
      have hval_coe : (valFn v : E) =
          ((splitPowerSum (splitLegA p) (splitLegB p) k : ℤ) : E) *
            (χE ((ZMod.isUnit_iff_coprime p q).mpr hcop_qp.symm).unit : E) := by
        dsimp only [valFn]
        rw [dite_eq_left ⟨hp_ge, hmod⟩]
        exact coe_mul_int_val _ _
      dsimp only [c_padic]
      rw [hval_coe, hc0_eq, map_mul, map_intCast]
      congr 1
      have hu_eq : ((ZMod.isUnit_iff_coprime p q).mpr hcop_qp.symm).unit =
          New.cyclotomicCharMod New.Ω q g := by
        apply Units.ext
        exact hcq_eq.symm
      rw [hu_eq]
      rfl
    · have hg_notH : g ∉ HGauss := by
        rw [HGauss, MonoidHom.mem_ker]
        intro h1
        have h4eq := hg_frob.cyclotomicCharMod_eq hA4
        rw [h1, Units.val_one] at h4eq
        have hmod_z : (p % 4 : ℕ) = 1 % 4 := by
          have := (ZMod.natCast_eq_natCast_iff p 1 4).mp (by simpa using h4eq.symm)
          exact this
        exact hmod (by omega)
      dsimp only [c_padic, c0, valFn]
      rw [dite_eq_right (fun h => hmod h.2), dite_eq_right hg_notH, zero_mul,
        show ((0 : 𝓞 E) : E) = 0 from map_zero (algebraMap (𝓞 E) E), map_zero]
  have hr_growth : ∀ (v : (standard ℚ).V) (j : InfinitePlace E),
      j (valFn v : E) ≤ T.bound * ((standard ℚ).q v : ℝ) ^ T.α j := by
    intro v j
    dsimp only [T]
    by_cases hcond : P₀ ≤ ((standard ℚ).p v).val ∧ ((standard ℚ).p v).val % 4 = 1
    · have hp_cop : Nat.Coprime ((standard ℚ).p v).val q :=
        ((standard ℚ).p v).prop.coprime_iff_not_dvd.mpr fun hdvd =>
          Nat.not_lt_of_ge (Nat.le_of_dvd (NeZero.pos q) hdvd)
            (by have hge := hcond.1; dsimp only [P₀] at hge; omega)
      have hval_coe : (valFn v : E) =
          ((splitPowerSum (splitLegA ((standard ℚ).p v).val) (splitLegB ((standard ℚ).p v).val) k : ℤ) : E) *
            (χE ((ZMod.isUnit_iff_coprime ((standard ℚ).p v).val q).mpr hp_cop).unit : E) := by
        dsimp only [valFn]
        rw [dite_eq_left hcond]
        exact coe_mul_int_val _ _
      rw [hval_coe, map_mul, hχE_inf _ j, mul_one]
      have hcast : j (((splitPowerSum (splitLegA ((standard ℚ).p v).val)
          (splitLegB ((standard ℚ).p v).val) k : ℤ) : E)) =
          |(splitPowerSum (splitLegA ((standard ℚ).p v).val)
            (splitLegB ((standard ℚ).p v).val) k : ℝ)| := by
        rw [← j.norm_embedding_eq, map_intCast, Complex.norm_intCast]
      have hqv : CurveBSD.BSD.FPlace.q v = ((standard ℚ).p v).val := std_q_eq_p v
      rw [hcast, hqv, Real.rpow_natCast]
      exact abs_splitPowerSum_le ((standard ℚ).p v).prop hcond.2 k
    · have hval0 : (valFn v : E) = 0 := by
        dsimp only [valFn]
        rw [dite_eq_right hcond]
        exact map_zero (algebraMap (𝓞 E) E)
      rw [hval0, map_zero]; positivity
  have hr_zero : ∀ v ∈ bad, valFn v = 0 := by
    intro v hv
    have hlt : ¬ P₀ ≤ ((standard ℚ).p v).val := fun hge => ((hmem_bad v).mpr hge) hv
    dsimp only [valFn]
    rw [dite_eq_right (fun h => hlt h.1)]
  let r : Run (standard ℚ) T :=
    { bad := bad
      π := MonoidHom.id GQ
      val := valFn
      onto := Function.surjective_id
      cont := continuous_id
      cyclo := fun _ => rfl
      small := hr_small
      unram := hr_unram
      frob := hr_frob
      growth := hr_growth
      zero := hr_zero }
  -- Step 5: Apply `CurveBSD.BSDSpec.Trace.Est.mild r` and feed into `exists_holomorphic_log_of_mild`!
  have hmild_r : CurveBSD.BSDSpec.Trace.Sums.Mild r.d ((4 * k : ℕ) : ℝ) :=
    CurveBSD.BSDSpec.Trace.Est.mild r
  have hrd_eq : r.d = fun n =>
      (if P₀ ≤ n ∧ n.Prime ∧ n % 4 = 1 then
        χ n * ((2 * Real.cos (8 * (k : ℝ) * primeAngle n) : ℝ) : ℂ) else 0) *
      ((Real.rpow (n : ℝ) ((4 * k : ℕ) : ℝ) : ℝ) : ℂ) := by
    funext n
    rw [CurveBSD.BSDSpec.Trace.Est.d_eq r n]
    by_cases hnp : n.Prime
    · rw [dite_eq_left hnp]
      let v : (standard ℚ).V := (⟨n, hnp⟩ : Nat.Primes)
      have hvp : ((standard ℚ).p v).val = n := std_p_val_eq v
      change ι_alg (valFn v : E) = _
      dsimp only [valFn]
      by_cases hcond : P₀ ≤ n ∧ n % 4 = 1
      · have hcondv : P₀ ≤ ((standard ℚ).p v).val ∧ ((standard ℚ).p v).val % 4 = 1 := by
          rwa [hvp]
        have hcop : Nat.Coprime ((standard ℚ).p v).val q :=
          ((standard ℚ).p v).prop.coprime_iff_not_dvd.mpr fun hdvd =>
            Nat.not_lt_of_ge (Nat.le_of_dvd (NeZero.pos q) hdvd) (by dsimp only [P₀] at hcondv; omega)
        have hval_coe : (valFn v : E) =
            ((splitPowerSum (splitLegA ((standard ℚ).p v).val) (splitLegB ((standard ℚ).p v).val) k : ℤ) : E) *
              (χE ((ZMod.isUnit_iff_coprime ((standard ℚ).p v).val q).mpr hcop).unit : E) := by
          dsimp only [valFn]
          rw [dite_eq_left hcondv]
          exact coe_mul_int_val _ _
        rw [hval_coe, ite_eq_left ⟨hcond.1, hnp, hcond.2⟩, map_mul, map_intCast, hι_χE]
        have hu_val : (((ZMod.isUnit_iff_coprime ((standard ℚ).p v).val q).mpr hcop).unit : ZMod q) =
            (n : ZMod q) := by change (((standard ℚ).p v).val : ZMod q) = _; rw [hvp]
        rw [hu_val, hvp, ← Complex.ofReal_intCast, splitPowerSum_complex hnp hcond.2 k]
        ring
      · have hcondv : ¬ (P₀ ≤ ((standard ℚ).p v).val ∧ ((standard ℚ).p v).val % 4 = 1) := by
          rwa [hvp]
        have hval0 : (valFn v : E) = 0 := by
          dsimp only [valFn]
          rw [dite_eq_right hcondv]
          exact map_zero (algebraMap (𝓞 E) E)
        rw [hval0, ite_eq_right (fun h => hcond ⟨h.1, h.2.2⟩), map_zero, zero_mul]
    · rw [dite_eq_right hnp, ite_eq_right (fun h => hnp h.2.1), zero_mul]
  rw [hrd_eq] at hmild_r
  exact exists_holomorphic_log_of_mild hk χ hmild_r

/-- Immediate GRH corollary: `gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * k) s ≠ 0`
for all `1 / 2 < s.re`. -/
theorem stage2_gaussian_grossen_ne_zero {q k : ℕ} [NeZero q] (hk : 1 ≤ k)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 / 2 < s.re) :
    gGrossenLFunctionM (liftDirichletToGaussian q χ) (8 * (k : ℤ)) s ≠ 0 := by
  obtain ⟨G, _, hGexp, _⟩ := stage2_gaussian_grossen_log_analytic hk χ
  rw [hGexp s hs]
  exact Complex.exp_ne_zero _

end

end GaussianNormMinor
