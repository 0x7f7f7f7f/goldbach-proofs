import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.LocalReciprocity in the Goldbach archive (Apache-2.0).

section ArtinProductPowers

/-!
Elementary contraction of principal units by residue-characteristic
powers. This suffices for any homomorphism with open kernel.
-/

namespace ArtinProduct

variable {K : Type*} [Field K] {u : AbsoluteValue K ℝ}

private theorem abv_pow_sub_one_le (hu : IsNonarchimedean (u : K → ℝ))
    {x : K} (hx : u (x - 1) ≤ 1) (i : ℕ) :
    u (x ^ i - 1) ≤ u (x - 1) := by
  have h : u x ≤ 1 := by
    have h' := hu (x - 1) 1
    rw [sub_add_cancel, map_one] at h'
    exact h'.trans (max_le hx le_rfl)
  induction i with
  | zero =>
    rw [pow_zero, sub_self, map_zero]
    exact u.nonneg _
  | succ i ih =>
    rw [pow_succ', show x * x ^ i - 1 = x * (x ^ i - 1) + (x - 1) by ring]
    refine (hu _ _).trans (max_le ?_ le_rfl)
    rw [map_mul]
    exact (mul_le_of_le_one_left (u.nonneg _) h).trans ih

private theorem abv_geom_sum_le (hu : IsNonarchimedean (u : K → ℝ))
    {x : K} (hx : u (x - 1) ≤ 1) (q : ℕ) :
    u (∑ i ∈ Finset.range q, x ^ i) ≤ max (u (x - 1)) (u (q : K)) := by
  have hsum (j : ℕ) : u ((∑ i ∈ Finset.range j, x ^ i) - (j : K)) ≤ u (x - 1) := by
    induction j with
    | zero => simpa using u.nonneg (x - 1)
    | succ j ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]
      exact (hu _ _).trans (max_le ih (abv_pow_sub_one_le hu hx j))
  have h := hu ((∑ i ∈ Finset.range q, x ^ i) - (q : K)) (q : K)
  rw [sub_add_cancel] at h
  exact h.trans (max_le_max (hsum q) le_rfl)

/-- A quantitative bound, also valid in ramified completions. -/
theorem abv_iterated_pow_le (hu : IsNonarchimedean (u : K → ℝ))
    {x : K} (hx : u (x - 1) ≤ 1) (q k : ℕ) :
    u (x ^ (q ^ k) - 1) ≤ max (u (x - 1)) (u (q : K)) ^ k := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have hy := abv_pow_sub_one_le hu hx (q ^ k)
    have hs := abv_geom_sum_le hu (hy.trans hx) q
    rw [pow_succ q k, pow_mul, ← geom_sum_mul, map_mul, pow_succ' (max _ _) k]
    exact mul_le_mul (hs.trans (max_le_max hy le_rfl)) ih (u.nonneg _)
      ((u.nonneg _).trans (le_max_left _ _))

/-- A sufficiently high q-power lands in any open subgroup of the
multiplicative group of the completion. -/
theorem principal_power_mem {L : Type*} [NormedField L] (ι : K →+* L)
    (hι : ∀ x, ‖ι x‖ = u x) (hu : IsNonarchimedean (u : K → ℝ))
    {x : K} (hx : u (x - 1) < 1) {q : ℕ} (hq : u (q : K) < 1)
    (g : Lˣ) (hg : (g : L) = ι x) (U : Subgroup Lˣ) (hU : IsOpen (U : Set Lˣ)) :
    ∃ k : ℕ, g ^ (q ^ k) ∈ U := by
  have ho : IsOpen (Units.val '' (U : Set Lˣ)) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ hU
  have h1 : (1 : L) ∈ Units.val '' (U : Set Lˣ) := ⟨1, U.one_mem, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho 1 h1
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (max_lt hx hq)
  have hm : ((g ^ (q ^ k) : Lˣ) : L) ∈ Metric.ball (1 : L) ε := by
    rw [Metric.mem_ball, dist_eq_norm, Units.val_pow_eq_pow_val, hg,
      ← map_pow, ← map_one ι, ← map_sub, hι]
    exact (abv_iterated_pow_le hu hx.le q k).trans_lt hk
  obtain ⟨b, hbU, heq⟩ := hb hm
  exact ⟨k, (Units.ext heq : b = g ^ (q ^ k)) ▸ hbU⟩

/-- At level p^(r+1), the (p-1)-st power of any character has exponent
dividing p^r. -/
theorem pow_pred_primary {p : ℕ} (hp : p.Prime) (r : ℕ) (x : (ZMod (p ^ (r + 1)))ˣ) :
    (x ^ (p - 1)) ^ (p ^ r) = 1 := by
  rw [← pow_mul, Nat.mul_comm (p - 1), ← Nat.totient_prime_pow_succ hp r]
  exact ZMod.pow_totient x

end ArtinProduct

end ArtinProductPowers

section ArtinProductNorm

/-! Conjugate products for the local principal-unit condition.
The source field B need not be Galois. -/

noncomputable section

namespace ArtinProduct

variable {p : ℕ} [Fact p.Prime]

private theorem norm_mul_sub_one_le {x y : ℂ_[p]} (hx : ‖x - 1‖ ≤ 1) :
    ‖x * y - 1‖ ≤ max ‖x - 1‖ ‖y - 1‖ := by
  have h : ‖x‖ ≤ 1 := by
    have h' := IsUltrametricDist.norm_add_le_max (x - 1) 1
    rw [sub_add_cancel, norm_one] at h'
    exact h'.trans (max_le hx le_rfl)
  rw [show x * y - 1 = (x - 1) + x * (y - 1) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) h

/-- The bound used to combine the products over different orbits. -/
theorem norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p]) (n : ℕ)
    (hf : ∀ i ∈ s, ‖f i - 1‖ ≤ ‖(p : ℂ_[p])‖ ^ n) :
    ‖(∏ i ∈ s, f i) - 1‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  have hle : ‖(p : ℂ_[p])‖ ≤ 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap']
    exact Padic.norm_p_lt_one.le
  have hb := pow_le_one₀ (norm_nonneg _) hle (n := n)
  refine Finset.prod_induction (s := s) f (fun x => ‖x - 1‖ ≤ ‖(p : ℂ_[p])‖ ^ n)
    (fun _ _ hx hy => (norm_mul_sub_one_le (hx.trans hb)).trans (max_le hx hy)) ?_ hf
  rw [sub_self, norm_zero]
  exact pow_nonneg (norm_nonneg _) _

theorem norm_prime_pow (n : ℕ) :
    ‖(p : ℂ_[p])‖ ^ n = (p : ℝ) ^ (-(n : ℤ)) := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p,
    inv_pow, zpow_neg, zpow_natCast]

theorem norm_rat (x : ℚ) :
    ‖algebraMap ℚ ℂ_[p] x‖ = ‖(x : ℚ_[p])‖ := by
  rw [← (algebraMap ℚ_[p] ℂ_[p]).map_rat_algebraMap x]
  exact norm_algebraMap' ℂ_[p] (x : ℚ_[p])

variable {B : Type*} [Field B] [NumberField B]

/-- Transfer the distance from 1 of a single orbit product to ℚₚ. -/
theorem norm_prod_embeddings_sub_one (a : B) :
    ‖(∏ σ : B →ₐ[ℚ] ℂ_[p], σ a) - 1‖ = ‖(Algebra.norm ℚ a : ℚ_[p]) - 1‖ := by
  rw [← Algebra.norm_eq_prod_embeddings ℚ ℂ_[p] a, ← map_one (algebraMap ℚ ℂ_[p]),
    ← map_sub, norm_rat, Rat.cast_sub, Rat.cast_one]

theorem norm_principal_of_embeddings {a : B} (ha : ∀ σ : B →ₐ[ℚ] ℂ_[p], ‖σ a - 1‖ < 1) :
    ‖(Algebra.norm ℚ a : ℚ_[p]) - 1‖ < 1 := by
  rw [← norm_prod_embeddings_sub_one]
  exact Finset.prod_induction (s := Finset.univ) (fun σ : B →ₐ[ℚ] ℂ_[p] => σ a)
    (fun x => ‖x - 1‖ < 1)
    (fun _ _ hx hy => (norm_mul_sub_one_le hx.le).trans_lt (max_lt hx hy))
    (by simp) (fun σ _ => ha σ)

end ArtinProduct

end
end ArtinProductNorm

section ArtinProductValuationCore

/-!
Extend a power congruence on algebraic integers to the entire valuation
ring. At the finite level generated by one element, the localization
of the ring of integers supplies a denominator of value one.
-/

open scoped NumberField IntermediateField
open NumberField IsDedekindDomain

noncomputable section

namespace ArtinProduct

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem valuation_integer_le_one (u : Valuation K Γ) (a : 𝓞 K) : u (a : K) ≤ 1 :=
  (Valuation.valuationSubring.integers u).isIntegral_iff_v_le_one.mp
    (RingOfIntegers.isIntegral_coe a).tower_top

/-- The contraction to the algebraic integers of the maximal ideal of u. -/
def valuationPrime (u : Valuation K Γ) : Ideal (𝓞 K) :=
  (IsLocalRing.maximalIdeal u.valuationSubring).comap
    ((algebraMap (𝓞 K) K).codRestrict u.valuationSubring (valuation_integer_le_one u))

theorem valuationPrime_isPrime (u : Valuation K Γ) : (valuationPrime u).IsPrime := by
  unfold valuationPrime
  infer_instance

theorem mem_valuationPrime (u : Valuation K Γ) (a : 𝓞 K) :
    a ∈ valuationPrime u ↔ u (a : K) < 1 :=
  u.mem_maximalIdeal_iff (a := ⟨(a : K), valuation_integer_le_one u a⟩)

/-- On a finite layer, either orientation of the local fraction works.
In the inverse orientation, integrality forces both entries to be units. -/
private theorem denominator_on_level (u : Valuation K Γ) [(valuationPrime u).IsMaximal]
    {E : Type*} [Field E] [NumberField E] [Algebra E K]
    (x : E) (hx : u (algebraMap E K x) ≤ 1) :
    ∃ a b : 𝓞 K, u (b : K) = 1 ∧ algebraMap E K x * (b : K) = (a : K) := by
  let P := (valuationPrime u).under (𝓞 E)
  have hP : P.IsMaximal := Ideal.IsMaximal.under (𝓞 E) (valuationPrime u)
  let w : HeightOneSpectrum (𝓞 E) :=
    ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField E)⟩
  obtain ⟨a, b, hab⟩ := w.exists_primeCompl_mul_eq_or_mul_eq x
  let j := algebraMap (𝓞 E) (𝓞 K)
  have hu : u (j b : K) = 1 := by
    have hb : j b ∉ valuationPrime u := b.property
    exact le_antisymm (valuation_integer_le_one u (j b))
      (le_of_not_gt fun h => hb ((mem_valuationPrime u (j b)).mpr h))
  have lift_eq (c d : 𝓞 E)
      (h : x * (c : E) = (d : E)) : algebraMap E K x * (j c : K) = (j d : K) := by
    change algebraMap E K x * algebraMap E K (c : E) = algebraMap E K (d : E)
    rw [← map_mul, h]
  rcases hab with h | h
  · exact ⟨j a, j b, hu, lift_eq b a h⟩
  · have he := lift_eq a b h
    refine ⟨j b, j a, ?_, he⟩
    apply eq_one_of_one_le_mul_right hx (valuation_integer_le_one u (j a))
    rw [← map_mul, he, hu]

/-- This also works for an infinite algebraic extension of B. -/
theorem valuation_unit_denominator (B : Type*) [Field B] [NumberField B]
    [Algebra B K] [Algebra.IsAlgebraic B K] (u : Valuation K Γ)
    [(valuationPrime u).IsMaximal] (x : K) (hx : u x ≤ 1) :
    ∃ a b : 𝓞 K, u (b : K) = 1 ∧ x * (b : K) = (a : K) := by
  have : FiniteDimensional B B⟮x⟯ := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := B) x)
  have : NumberField B⟮x⟯ := NumberField.of_module_finite B B⟮x⟯
  exact denominator_on_level u (IntermediateField.AdjoinSimple.gen B x) hx

private theorem unit_of_pow_congruence (u : Valuation K Γ) {x y : K} {m : ℕ}
    (hx : u x = 1) (h : u (y - x ^ m) < 1) : u y = 1 := by
  have e : u (x ^ m) = 1 := by rw [map_pow, hx, one_pow]
  exact (u.map_eq_of_sub_lt (h.trans_eq e.symm)).trans e

variable {B : Type*} [Field B] [Algebra B K] [Algebra.IsAlgebraic B K]

/-- A congruence on global integers suffices on local integers as well.
The cases m = 1 and m = #k(v) give inertia and arithmetic Frobenius. -/
theorem valuation_residue_pow [NumberField B] (u : Valuation K Γ)
    [(valuationPrime u).IsMaximal] (σ : Gal(K/B)) (m : ℕ)
    (h : ∀ a : 𝓞 K, u (σ (a : K) - (a : K) ^ m) < 1) :
    ∀ x : K, u x ≤ 1 → u (σ x - x ^ m) < 1 := by
  intro x hx
  obtain ⟨a, b, hb, hab⟩ := valuation_unit_denominator B u x hx
  have hs := unit_of_pow_congruence u hb (h b)
  have he : (σ x - x ^ m) * σ (b : K) =
      (σ (a : K) - (a : K) ^ m) - x ^ m * (σ (b : K) - (b : K) ^ m) := by
    rw [← hab, map_mul, mul_pow]
    ring
  have hsmall : u (x ^ m * (σ (b : K) - (b : K) ^ m)) < 1 := by
    rw [map_mul, map_pow]
    exact mul_lt_of_le_one_of_lt (pow_le_one₀ zero_le hx) (h b)
  have hdiff := u.map_sub_lt (h a) hsmall
  rwa [← he, map_mul, hs, mul_one] at hdiff

/-- Preservation of units forces preservation of every value. By
algebraicity, some positive power of u x comes from the base field. -/
theorem valuation_isometry_of_residue_pow (u : Valuation K Γ) (σ : Gal(K/B)) (m : ℕ)
    (h : ∀ x : K, u x ≤ 1 → u (σ x - x ^ m) < 1) (x : K) : u (σ x) = u x := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  obtain ⟨n, b, hn, _, he⟩ := u.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := B) x)
  have hb : u (algebraMap B K b) ≠ 0 := by
    rw [← he]
    exact pow_ne_zero _ (u.ne_zero_iff.mpr hx)
  have hu : u (x ^ n / algebraMap B K b) = 1 := by
    rw [u.map_div, map_pow, he, div_self hb]
  have hs := unit_of_pow_congruence u hu (h _ hu.le)
  rw [map_div₀ σ, map_pow σ, σ.commutes, u.map_div, map_pow, div_eq_one_iff_eq hb,
    ← he] at hs
  exact (pow_left_inj₀ zero_le zero_le hn.ne').mp hs

end ArtinProduct

end
end ArtinProductValuationCore

section ArtinProductIntegral

/-!
An algebraic Galois extension of a number field, possibly infinite.
The Krull topology and the discrete action on integral elements allow
the profinite lifting theorems in Mathlib.RingTheory.Invariant.Profinite.
-/

open scoped NumberField Pointwise
open NumberField IsDedekindDomain

namespace ArtinProduct

variable {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- The fraction field argument works for the integral closure in Ω
even when Ω has infinite degree. -/
theorem integers_galois (K Ω : Type*) [Field K] [NumberField K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] : IsGaloisGroup Gal(Ω/K) (𝓞 K) (𝓞 Ω) := by
  have : Algebra.IsAlgebraic (𝓞 K) Ω := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic K Ω)
  have : IsFractionRing (𝓞 Ω) Ω := IsIntegralClosure.isFractionRing_of_algebraic
    (𝓞 K) (𝓞 Ω) fun x hx =>
      IsFractionRing.to_map_eq_zero_iff.mp ((map_eq_zero (algebraMap K Ω)).mp
        ((IsScalarTower.algebraMap_apply (𝓞 K) K Ω x).symm.trans hx))
  exact IsGaloisGroup.of_isFractionRing Gal(Ω/K) (𝓞 K) (𝓞 Ω) K Ω

theorem continuous_integer_action (K Ω : Type*) [Field K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] [TopologicalSpace (𝓞 Ω)] [DiscreteTopology (𝓞 Ω)] :
    ContinuousSMul Gal(Ω/K) (𝓞 Ω) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro x
  refine Subgroup.isOpen_mono ?_ (stabilizer_isOpen_of_isIntegral (K := K) (x : Ω))
  intro σ hσ
  exact MulAction.mem_stabilizer_iff.mpr
    (RingOfIntegers.ext (MulAction.mem_stabilizer_iff.mp hσ))

theorem conjugate_integer_primes (P Q : Ideal (𝓞 Ω)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 K) = Q.under (𝓞 K)) : ∃ σ : Gal(Ω/K), Q = σ • P := by
  letI : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have := continuous_integer_action K Ω
  have := integers_galois K Ω
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := Gal(Ω/K)) P Q h

/-- A lift of a given residue automorphism, with the formula on
integral representatives. -/
theorem lift_residue_action (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 Ω)) [Q.IsPrime] [Q.LiesOver P]
    (f : (𝓞 Ω ⧸ Q) ≃ₐ[𝓞 K ⧸ P] (𝓞 Ω ⧸ Q)) :
    ∃ σ : Gal(Ω/K), σ ∈ MulAction.stabilizer Gal(Ω/K) Q ∧
      ∀ x : 𝓞 Ω, Ideal.Quotient.mk Q (σ • x) = f (Ideal.Quotient.mk Q x) := by
  letI : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have := continuous_integer_action K Ω
  have := integers_galois K Ω
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(Ω/K)) P Q f
  exact ⟨σ.val, σ.property, fun x => DFunLike.congr_fun hσ (Ideal.Quotient.mk Q x)⟩

/-- Arithmetic Frobenius at Q relative to the finite residue field of v. -/
def AbsoluteFrobenius (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 Ω))
    (σ : Gal(Ω/K)) : Prop :=
  ∀ x : 𝓞 Ω, σ • x - x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q

/-- The residue field upstairs may be infinite. -/
theorem absolute_frobenius_exists (v : HeightOneSpectrum (𝓞 K))
    (Q : Ideal (𝓞 Ω)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    ∃ σ : Gal(Ω/K), AbsoluteFrobenius v Q σ := by
  have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q v.asIdeal
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  letI : Field (𝓞 Ω ⧸ Q) := Ideal.Quotient.field Q
  letI := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ v.asIdeal) (𝓞 Ω ⧸ Q)
  obtain ⟨σ, _, hf⟩ := lift_residue_action v.asIdeal Q f
  refine ⟨σ, fun x => ?_⟩
  rw [← Ideal.Quotient.eq, map_pow, Nat.card_eq_fintype_card]
  exact hf x

end ArtinProduct

end ArtinProductIntegral

section ArtinProductLift

/-!
Surjectivity on decomposition and inertia groups in a Galois tower,
including an infinite top field. The correction by a residue lift follows
the finite proof of Ideal.map_inertia_of_surjective in Mathlib, with the
profinite action of Gal(Ω/F) in the kernel of restriction.
-/

open scoped NumberField Pointwise
open NumberField IsDedekindDomain

namespace ArtinProduct

theorem AbsoluteFrobenius.mul_inv_mem_inertia {B Ω : Type*} [Field B] [NumberField B]
    [Field Ω] [Algebra B Ω] {v : HeightOneSpectrum (𝓞 B)} {Q : Ideal (𝓞 Ω)}
    {σ τ : Gal(Ω/B)} (hσ : AbsoluteFrobenius v Q σ) (hτ : AbsoluteFrobenius v Q τ) :
    σ * τ⁻¹ ∈ Q.inertia Gal(Ω/B) := by
  intro x
  change (σ * τ⁻¹) • x - x ∈ Q
  have h := sub_mem (hσ (τ⁻¹ • x)) (hτ (τ⁻¹ • x))
  simpa only [mul_smul, smul_inv_smul, sub_sub_sub_cancel_right] using h

variable {B F Ω : Type*} [Field B] [NumberField B] [Field F] [NumberField F]
variable [Field Ω] [Algebra B F] [Algebra F Ω] [Algebra B Ω] [IsScalarTower B F Ω]
variable [IsGalois B F] [IsGalois B Ω]

theorem restrict_integer_smul (σ : Gal(Ω/B)) (x : 𝓞 F) :
    algebraMap (𝓞 F) (𝓞 Ω) (AlgEquiv.restrictNormalHom F σ • x) =
      σ • algebraMap (𝓞 F) (𝓞 Ω) x := by
  apply RingOfIntegers.ext
  exact AlgEquiv.restrictNormal_commutes σ F (x : F)

theorem restrict_relative_eq_one (B : Type*) [Field B] [Algebra B F] [Algebra B Ω]
    [IsScalarTower B F Ω] [IsGalois B F] (δ : Gal(Ω/F)) :
    AlgEquiv.restrictNormalHom F (δ.restrictScalars B) = 1 := by
  apply AlgEquiv.ext
  intro x
  apply (algebraMap F Ω).injective
  exact (AlgEquiv.restrictNormal_commutes (δ.restrictScalars B) F x).trans (δ.commutes x)

variable (P : Ideal (𝓞 F)) (Q : Ideal (𝓞 Ω)) [Q.IsPrime] [Q.LiesOver P]

/-- Correct any lift of τ by an automorphism fixing F to preserve Q. -/
theorem lift_prime_stabilizer (τ : Gal(F/B)) (hτ : τ ∈ MulAction.stabilizer Gal(F/B) P) :
    ∃ σ : Gal(Ω/B), σ ∈ MulAction.stabilizer Gal(Ω/B) Q ∧
      AlgEquiv.restrictNormalHom F σ = τ := by
  have : IsGalois F Ω := IsGalois.tower_top_of_isGalois B F Ω
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := B) (K₁ := F) Ω τ
  have hs := MulAction.mem_stabilizer_iff.mp hτ
  have h : (σ • Q).under (𝓞 F) = Q.under (𝓞 F) := by
    ext x
    rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      ← restrict_integer_smul (F := F), ← Ideal.mem_under, ← Ideal.over_def Q P,
      map_inv, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hs]
  obtain ⟨δ, hδ⟩ := conjugate_integer_primes (K := F) (σ • Q) Q h
  refine ⟨δ.restrictScalars B * σ, ?_, ?_⟩
  · rw [MulAction.mem_stabilizer_iff, mul_smul]
    exact hδ.symm
  · rw [map_mul, restrict_relative_eq_one, one_mul]

/-- A second correction, by the inverse of a relative residue lift,
makes the lift act trivially on every residue class. -/
theorem lift_prime_inertia (τ : Gal(F/B)) (hτ : τ ∈ P.inertia Gal(F/B)) :
    ∃ σ : Gal(Ω/B), σ ∈ Q.inertia Gal(Ω/B) ∧ AlgEquiv.restrictNormalHom F σ = τ := by
  have : IsGalois F Ω := IsGalois.tower_top_of_isGalois B F Ω
  obtain ⟨σ, hσ, rfl⟩ := lift_prime_stabilizer P Q τ (P.inertia_le_stabilizer hτ)
  let s : MulAction.stabilizer Gal(Ω/B) Q := ⟨σ, hσ⟩
  let f : (𝓞 Ω ⧸ Q) ≃ₐ[𝓞 F ⧸ P] (𝓞 Ω ⧸ Q) :=
    { __ := Ideal.Quotient.stabilizerHom Q (Q.under ℤ) Gal(Ω/B) s
      commutes' y := by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hx : AlgEquiv.restrictNormalHom F σ • x - x ∈ P := hτ x
        rw [Ideal.over_def Q P, Ideal.mem_under, map_sub, restrict_integer_smul,
          ← Ideal.Quotient.eq] at hx
        exact hx }
  obtain ⟨δ, hδ, hf⟩ := lift_residue_action P Q f
  refine ⟨(δ.restrictScalars B)⁻¹ * σ, ?_, ?_⟩
  · intro x
    have hx : σ • x - δ • x ∈ Q := Ideal.Quotient.eq.mp (hf x).symm
    rw [← MulAction.mem_stabilizer_iff.mp hδ, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      smul_sub, inv_smul_smul] at hx
    change ((δ.restrictScalars B)⁻¹ * σ) • x - x ∈ Q
    rw [mul_smul]
    exact hx
  · rw [map_mul, map_inv, restrict_relative_eq_one, inv_one, one_mul]

theorem restrict_absolute_frobenius (v : HeightOneSpectrum (𝓞 B))
    {σ : Gal(Ω/B)} (hσ : AbsoluteFrobenius v Q σ) :
    AbsoluteFrobenius v P (AlgEquiv.restrictNormalHom F σ) := by
  intro x
  rw [Ideal.over_def Q P, Ideal.mem_under, map_sub, map_pow, restrict_integer_smul]
  exact hσ (algebraMap (𝓞 F) (𝓞 Ω) x)

/-- Prescribe both the automorphism at the finite layer and the absolute
Frobenius action at a chosen prime of Ω above it. -/
theorem lift_prime_frobenius (v : HeightOneSpectrum (𝓞 B)) [P.LiesOver v.asIdeal]
    (τ : Gal(F/B)) (hτ : AbsoluteFrobenius v P τ) :
    ∃ σ : Gal(Ω/B), AbsoluteFrobenius v Q σ ∧ AlgEquiv.restrictNormalHom F σ = τ := by
  have : Q.LiesOver v.asIdeal := Ideal.LiesOver.trans Q P v.asIdeal
  obtain ⟨σ, hσ⟩ := absolute_frobenius_exists v Q
  let τ₀ := AlgEquiv.restrictNormalHom F σ
  have h₀ : AbsoluteFrobenius v P τ₀ := restrict_absolute_frobenius P Q v hσ
  obtain ⟨δ, hδ, he⟩ := lift_prime_inertia P Q _ (hτ.mul_inv_mem_inertia h₀)
  refine ⟨δ * σ, ?_, ?_⟩
  · intro x
    have h : δ • (σ • x) - σ • x ∈ Q := hδ (σ • x)
    rw [mul_smul]
    simpa only [sub_add_sub_cancel] using add_mem h (hσ x)
  · rw [map_mul, he]
    exact inv_mul_cancel_right τ τ₀

end ArtinProduct

end ArtinProductLift

section ArtinProductRamification

/-!
Detect ramification on the faithful character quotient F/B. No
unramifiedness assumption is made on a larger field realising the
original Galois action.
-/

open scoped NumberField
open NumberField IsDedekindDomain

namespace ArtinProduct

variable {B F : Type*} [Field B] [NumberField B] [Field F] [NumberField F] [Algebra B F]

/-- In the tower E/F/B, e(W/B) = e(W/F) exactly when the middle
prime is unramified over B. Neither step needs to be Galois. -/
theorem unramified_iff_index_unchanged {E : Type*} [Field E] [NumberField E]
    [Algebra F E] [Algebra B E] [IsScalarTower B F E]
    (P : Ideal (𝓞 F)) (W : Ideal (𝓞 E)) [P.IsPrime] [W.IsPrime] [W.LiesOver P] :
    Algebra.IsUnramifiedAt (𝓞 B) P ↔ W.ramificationIdx (𝓞 B) = W.ramificationIdx (𝓞 F) := by
  rw [← Ideal.ramificationIdx_eq_one_iff, Ideal.ramificationIdx_tower (R := 𝓞 B) P W]
  have hp : 0 < W.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos (R := 𝓞 F) (q := W)
  constructor
  · intro h
    rw [h, one_mul]
  · intro h
    apply mul_right_cancel₀ hp.ne'
    rwa [one_mul]

variable [IsGalois B F]
variable {Ω : Type*} [Field Ω] [Algebra F Ω] [Algebra B Ω] [IsScalarTower B F Ω]
variable [IsGalois B Ω] {A : Type*} [Group A]

/-- It suffices that every element of the character kernel fixes F.
In the application F is exactly the fixed field of that kernel. -/
theorem inertia_trivial_on_subfield (θ : Gal(Ω/B) →* A)
    (P : Ideal (𝓞 F)) (Q : Ideal (𝓞 Ω)) [Q.IsPrime] [Q.LiesOver P]
    (hker : ∀ σ : Gal(Ω/B), θ σ = 1 → AlgEquiv.restrictNormalHom F σ = 1)
    (hi : ∀ σ ∈ Q.inertia Gal(Ω/B), θ σ = 1) :
    P.inertia Gal(F/B) = ⊥ := by
  apply bot_unique
  intro τ hτ
  obtain ⟨σ, hσ, rfl⟩ := lift_prime_inertia P Q τ hτ
  exact hker σ (hi σ hσ)

/-- The index at the quotient is the cardinality of its finite inertia group. -/
theorem index_one_of_absolute_inertia (θ : Gal(Ω/B) →* A)
    (P : Ideal (𝓞 F)) (Q : Ideal (𝓞 Ω)) [P.IsPrime] [Q.IsPrime] [Q.LiesOver P]
    (hker : ∀ σ : Gal(Ω/B), θ σ = 1 → AlgEquiv.restrictNormalHom F σ = 1)
    (hi : ∀ σ ∈ Q.inertia Gal(Ω/B), θ σ = 1) :
    P.ramificationIdx (𝓞 B) = 1 := by
  have : Finite Gal(F/B) := IsGaloisGroup.finite Gal(F/B) B F
  have h := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(F/B)) (P.under (𝓞 B)) P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ P Gal(F/B),
    inertia_trivial_on_subfield θ P Q hker hi, Subgroup.card_bot] at h
  exact h.symm

/-- A faithful descended character supplies the kernel inclusion. -/
theorem unramified_of_absolute_inertia (θ : Gal(Ω/B) →* A) (ψ : Gal(F/B) →* A)
    (hinj : Function.Injective ψ) (hres : ∀ σ : Gal(Ω/B), ψ (σ.restrictNormal F) = θ σ)
    (P : Ideal (𝓞 F)) (Q : Ideal (𝓞 Ω)) [P.IsPrime] [Q.IsPrime] [Q.LiesOver P]
    (hi : ∀ σ ∈ Q.inertia Gal(Ω/B), θ σ = 1) :
    Algebra.IsUnramifiedAt (𝓞 B) P := by
  apply Ideal.ramificationIdx_eq_one_iff.mp
  refine index_one_of_absolute_inertia θ P Q ?_ hi
  intro σ hσ
  exact hinj ((hres σ).trans (hσ.trans (map_one ψ).symm))

end ArtinProduct

end ArtinProductRamification

section ArtinProductAbsoluteAway

/-!
At an off-p place, the absolute input can be checked at one arbitrary
prime of the algebraic closure. Descent and finite Galois conjugacy
transport it to the prime selected for the finite Artin symbol.
-/

open scoped NumberField Pointwise
open NumberField IsDedekindDomain

namespace ArtinProduct

variable {B Ω A : Type*} [Field B] [NumberField B] [Field Ω] [Algebra B Ω] [Group A]

/-- Only one prime above v is required. In the second case, even one
choice of a Frobenius lift with trivial character would suffice. -/
def AbsoluteAwayAt (θ : Gal(Ω/B) →* A) (a : Bˣ) (v : HeightOneSpectrum (𝓞 B)) : Prop :=
  HeightOneSpectrum.adicAbv B v ((a : B) - 1) < 1 ∨
    ∃ Q : Ideal (𝓞 Ω), Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧
      (∀ σ ∈ Q.inertia Gal(Ω/B), θ σ = 1) ∧
      (HeightOneSpectrum.adicAbv B v (a : B) ≠ 1 →
        ∀ σ : Gal(Ω/B), AbsoluteFrobenius v Q σ → θ σ = 1)

theorem AbsoluteAwayAt.of_forall {θ : Gal(Ω/B) →* A} {a : Bˣ} {v : HeightOneSpectrum (𝓞 B)}
    (h : ∀ Q : Ideal (𝓞 Ω), Q.IsPrime → Q.LiesOver v.asIdeal →
      (∀ σ ∈ Q.inertia Gal(Ω/B), θ σ = 1) ∧
      (HeightOneSpectrum.adicAbv B v (a : B) ≠ 1 →
        ∀ σ : Gal(Ω/B), AbsoluteFrobenius v Q σ → θ σ = 1)) :
    AbsoluteAwayAt θ a v := by
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ω) v.asIdeal
  exact Or.inr ⟨Q, hQ.isPrime, hQv, h Q hQ.isPrime hQv⟩

/-- Inertia triviality makes the value independent of the Frobenius lift. -/
theorem AbsoluteAwayAt.of_one_frobenius {θ : Gal(Ω/B) →* A} {a : Bˣ}
    {v : HeightOneSpectrum (𝓞 B)} (Q : Ideal (𝓞 Ω)) [Q.IsPrime] [Q.LiesOver v.asIdeal]
    (hi : ∀ σ ∈ Q.inertia Gal(Ω/B), θ σ = 1)
    (hf : HeightOneSpectrum.adicAbv B v (a : B) ≠ 1 →
      ∃ τ : Gal(Ω/B), AbsoluteFrobenius v Q τ ∧ θ τ = 1) : AbsoluteAwayAt θ a v := by
  refine Or.inr ⟨Q, inferInstance, inferInstance, hi, ?_⟩
  intro ha σ hσ
  obtain ⟨τ, hτ, ht⟩ := hf ha
  have h := hi _ (hσ.mul_inv_mem_inertia hτ)
  rwa [map_mul, map_inv, ht, inv_one, mul_one] at h

variable {F : Type*} [Field F] [NumberField F] [Algebra B F] [Algebra F Ω]
variable [IsScalarTower B F Ω] [IsGalois B F] [IsGalois B Ω]

/-- Take a faithful quotient by the kernel of θ. Inertia is dealt with
on that quotient before adjoining any additional roots of unity. -/
theorem descend_away_at (θ : Gal(Ω/B) →* A) (ψ : Gal(F/B) →* A)
    (hinj : Function.Injective ψ) (hres : ∀ σ : Gal(Ω/B), ψ (σ.restrictNormal F) = θ σ)
    (a : Bˣ) (v : HeightOneSpectrum (𝓞 B)) (h : AbsoluteAwayAt θ a v)
    (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver v.asIdeal] :
    HeightOneSpectrum.adicAbv B v ((a : B) - 1) < 1 ∨
      (Algebra.IsUnramifiedAt (𝓞 B) P ∧
        (HeightOneSpectrum.adicAbv B v (a : B) ≠ 1 →
          ∃ τ : Gal(F/B), IsArithFrobAt (𝓞 B) τ P ∧ ψ τ = 1)) := by
  rcases h with ha | ⟨Q, hQ, hQv, hi, hf⟩
  · exact Or.inl ha
  have : Finite Gal(F/B) := IsGaloisGroup.finite Gal(F/B) B F
  let R := Q.under (𝓞 F)
  have : Q.LiesOver R := ⟨rfl⟩
  have : R.IsPrime := Ideal.IsPrime.under (𝓞 F) Q
  have : R.LiesOver v.asIdeal := Ideal.LiesOver.tower_bot Q R v.asIdeal
  have hu := unramified_of_absolute_inertia θ ψ hinj hres R Q hi
  refine Or.inr ⟨?_, ?_⟩
  · rw [← Ideal.ramificationIdx_eq_one_iff,
      Ideal.ramificationIdx_eq_of_isGaloisGroup v.asIdeal P R Gal(F/B)]
    exact Ideal.ramificationIdx_eq_one_iff.mpr hu
  · intro ha
    obtain ⟨σ, hσ⟩ := absolute_frobenius_exists v Q
    let τ := AlgEquiv.restrictNormalHom F σ
    have hτ : IsArithFrobAt (𝓞 B) τ R := by
      intro x
      rw [← Ideal.over_def R v.asIdeal]
      exact restrict_absolute_frobenius R Q v hσ x
    have ht : ψ τ = 1 := (hres σ).trans (hf ha σ hσ)
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal R P Gal(F/B)
    refine ⟨g * τ * g⁻¹, ?_, ?_⟩
    · rw [← hg]
      exact IsArithFrobAt.conj hτ g
    · rw [map_mul, map_mul, map_inv, ht, mul_one, mul_inv_cancel]

end ArtinProduct

end ArtinProductAbsoluteAway

section ArtinProductValuationPlace

/-!
A real-valued extension of the finite-place absolute value. Embed the
algebraic extension into an algebraic closure of the completion and
pull back its spectral norm. The normalization on B is exact.
-/

open scoped NumberField NNReal
open NumberField IsDedekindDomain

noncomputable section

namespace ArtinProduct

variable {B : Type*} [Field B] [NumberField B]

/-- Contraction to the rational integers in ℚ. The definition agrees
with the contraction used in the Artin product. -/
def rationalBelow (v : HeightOneSpectrum (𝓞 B)) : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := v.asIdeal.under (𝓞 ℚ)
  isPrime := inferInstance
  ne_bot := Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField ℚ)

def residuePrime (v : HeightOneSpectrum (𝓞 B)) : Nat.Primes :=
  Rat.HeightOneSpectrum.primesEquiv (rationalBelow v)

theorem residuePrime_eq_iff (v : HeightOneSpectrum (𝓞 B)) (p : Nat.Primes) :
    residuePrime v = p ↔
      rationalBelow v = (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_eq_iff_eq_symm_apply

theorem residuePrime_ne_of_not_above {v : HeightOneSpectrum (𝓞 B)} {p : Nat.Primes}
    (h : rationalBelow v ≠ (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p) :
    (residuePrime v).1 ≠ p.1 :=
  fun e => h ((residuePrime_eq_iff v p).mp (Subtype.ext e))

theorem nat_mem_iff_residuePrime_dvd (v : HeightOneSpectrum (𝓞 B)) (n : ℕ) :
    (n : 𝓞 B) ∈ v.asIdeal ↔ (residuePrime v).1 ∣ n := by
  change _ ↔ Rat.HeightOneSpectrum.natGenerator (rationalBelow v) ∣ n
  rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff,
    ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) n, Ideal.apply_mem_of_equiv_iff]
  change _ ↔ (n : 𝓞 ℚ) ∈ v.asIdeal.under (𝓞 ℚ)
  rw [Ideal.mem_under, map_natCast]

theorem residuePrime_charP (v : HeightOneSpectrum (𝓞 B)) :
    CharP (𝓞 B ⧸ v.asIdeal) (residuePrime v).1 := by
  constructor
  intro n
  rw [← map_natCast (Ideal.Quotient.mk v.asIdeal) n, Ideal.Quotient.eq_zero_iff_mem,
    nat_mem_iff_residuePrime_dvd]

theorem absNorm_eq_residuePrime_pow (v : HeightOneSpectrum (𝓞 B)) :
    ∃ f : ℕ, 0 < f ∧ Ideal.absNorm v.asIdeal = (residuePrime v).1 ^ f := by
  obtain ⟨q, f, hf, hq, hp, he⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have h := (Nat.prime_dvd_prime_iff_eq (residuePrime v).2 hp).mp
    ((nat_mem_iff_residuePrime_dvd v q).mp hq)
  exact ⟨f, hf, by rw [h, he]⟩

/-- The valuation on the algebraic closure of a complete ultrametric field. -/
private def spectralValuation (L : Type*) [NontriviallyNormedField L]
    [CompleteSpace L] [IsUltrametricDist L] :
    Valuation (AlgebraicClosure L) ℝ≥0 := by
  letI := spectralNorm.normedField L (AlgebraicClosure L)
  exact { toFun := fun x => ‖x‖₊
          map_zero' := nnNorm_zero
          map_one' := nnNorm_one
          map_mul' := nnNorm_mul
          map_add_le_max' := fun x y =>
            isNonarchimedean_spectralNorm (K := L) (L := AlgebraicClosure L) x y }

private theorem spectralValuation_base {L : Type*} [NontriviallyNormedField L]
    [CompleteSpace L] [IsUltrametricDist L] (x : L) :
    (spectralValuation L (algebraMap L (AlgebraicClosure L) x) : ℝ) = ‖x‖ :=
  spectralNorm_extends (L := AlgebraicClosure L) x

/-- One fixed valuation for both local actions and the tests on B. -/
structure ValuationBridge (v : HeightOneSpectrum (𝓞 B)) (Ω : Type*) [Field Ω] [Algebra B Ω] where
  algebraic : Algebra.IsAlgebraic B Ω
  u : Valuation Ω ℝ≥0
  map_base : ∀ x : B, (u (algebraMap B Ω x) : ℝ) = HeightOneSpectrum.adicAbv B v x

/-- Extend the exact normalization to any algebraic extension of B. -/
def ValuationBridge.extend (v : HeightOneSpectrum (𝓞 B)) (Ω : Type*) [Field Ω]
    [Algebra B Ω] [Algebra.IsAlgebraic B Ω] : ValuationBridge v Ω := by
  let L := v.adicCompletion B
  letI : NontriviallyNormedField L :=
    Valued.toNontriviallyNormedField (L := L) (Γ₀ := WithZero (Multiplicative ℤ))
  have : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (Valued.isNonarchimedean_norm (L := L) (Γ₀ := WithZero (Multiplicative ℤ)))
  letI : Algebra B L := (FinitePlace.embedding (K := B) v).toAlgebra
  let i : Ω →ₐ[B] AlgebraicClosure L := IsAlgClosed.lift
  refine ⟨inferInstance, (spectralValuation L).comap i.toRingHom, ?_⟩
  intro x
  change (spectralValuation L (i (algebraMap B Ω x)) : ℝ) = _
  rw [i.commutes, IsScalarTower.algebraMap_apply B L (AlgebraicClosure L),
    spectralValuation_base]
  exact FinitePlace.norm_embedding v x

/-- The application only needs B as an algebra in the fixed algebraic closure. -/
def valuationAt [Algebra B (AlgebraicClosure ℚ)] (v : HeightOneSpectrum (𝓞 B)) :
    ValuationBridge v (AlgebraicClosure ℚ) := by
  have : IsScalarTower ℚ B (AlgebraicClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic B (AlgebraicClosure ℚ) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) B
  exact ValuationBridge.extend v (AlgebraicClosure ℚ)

namespace ValuationBridge

variable {v : HeightOneSpectrum (𝓞 B)} {Ω : Type*} [Field Ω] [Algebra B Ω]
variable (w : ValuationBridge v Ω)

theorem lt_one_iff (x : B) :
    w.u (algebraMap B Ω x) < 1 ↔ HeightOneSpectrum.adicAbv B v x < 1 := by
  change (w.u (algebraMap B Ω x) : ℝ) < 1 ↔ _
  rw [w.map_base]

theorem le_one_iff (x : B) :
    w.u (algebraMap B Ω x) ≤ 1 ↔ HeightOneSpectrum.adicAbv B v x ≤ 1 := by
  change (w.u (algebraMap B Ω x) : ℝ) ≤ 1 ↔ _
  rw [w.map_base]

theorem eq_one_iff (x : B) :
    w.u (algebraMap B Ω x) = 1 ↔ HeightOneSpectrum.adicAbv B v x = 1 := by
  rw [← w.map_base]
  exact ⟨fun h => by rw [h, NNReal.coe_one], fun h => NNReal.eq h⟩

theorem integer_lt_one_iff (x : 𝓞 B) :
    w.u (algebraMap B Ω (algebraMap (𝓞 B) B x)) < 1 ↔ x ∈ v.asIdeal := by
  rw [w.lt_one_iff, ← FinitePlace.norm_embedding]
  exact FinitePlace.norm_lt_one_iff_mem (K := B) v x

theorem nat_lt_one_iff (n : ℕ) : w.u (n : Ω) < 1 ↔ (residuePrime v).1 ∣ n := by
  rw [← nat_mem_iff_residuePrime_dvd]
  simpa only [map_natCast] using w.integer_lt_one_iff (n : 𝓞 B)

theorem residue_lt_one : w.u ((residuePrime v).1 : Ω) < 1 :=
  (w.nat_lt_one_iff _).mpr dvd_rfl

theorem lt_one_of_above {ℓ : Nat.Primes}
    (h : rationalBelow v = (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ℓ) :
    w.u (ℓ.1 : Ω) < 1 := by
  rw [← (residuePrime_eq_iff v ℓ).mpr h]
  exact w.residue_lt_one

theorem char_lt_one (ℓ : ℕ) [hℓ : CharP (𝓞 B ⧸ v.asIdeal) ℓ] : w.u (ℓ : Ω) < 1 := by
  rw [← CharP.eq _ (residuePrime_charP v) hℓ]
  exact w.residue_lt_one

theorem other_prime_unit {p : ℕ} (hp : p.Prime) (hne : (residuePrime v).1 ≠ p) :
    w.u (p : Ω) = 1 := by
  have h := (w.le_one_iff (p : B)).mpr (HeightOneSpectrum.adicAbv_natCast_le_one B v p)
  rw [map_natCast] at h
  apply h.eq_of_not_lt
  rw [w.nat_lt_one_iff, Nat.prime_dvd_prime_iff_eq (residuePrime v).2 hp]
  exact hne

/-- The hypothesis reduces definitionally to ¬ Above p v when the
finite-place Artin modules are imported. -/
theorem unit_of_not_above {p : Nat.Primes}
    (h : rationalBelow v ≠ (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p) :
    w.u (p.1 : Ω) = 1 :=
  w.other_prime_unit p.2 (residuePrime_ne_of_not_above h)

end ValuationBridge

end ArtinProduct

end
end ArtinProductValuationPlace

section ArtinProductValuation

/-!
The same extension of the finite-place valuation controls inertia and
arithmetic Frobenius. Its centre on the global integers is the prime
used to supply the off-p hypothesis of the Artin product.
-/

open scoped NumberField NNReal Pointwise
open NumberField IsDedekindDomain

noncomputable section

namespace ArtinProduct

variable {B Ω : Type*} [Field B] [NumberField B] [Field Ω] [Algebra B Ω]
variable {v : HeightOneSpectrum (𝓞 B)}

namespace ValuationBridge

variable (w : ValuationBridge v Ω)

/-- The prime of the global integers determined by this valuation. -/
abbrev Q : Ideal (𝓞 Ω) := valuationPrime w.u

theorem prime : w.Q.IsPrime := valuationPrime_isPrime w.u

theorem mem_Q (a : 𝓞 Ω) : a ∈ w.Q ↔ w.u (a : Ω) < 1 :=
  mem_valuationPrime w.u a

theorem liesOver : w.Q.LiesOver v.asIdeal := by
  constructor
  ext a
  rw [Ideal.mem_under, w.mem_Q]
  exact (w.integer_lt_one_iff a).symm

theorem maximal : w.Q.IsMaximal := by
  have : w.Q.IsPrime := w.prime
  have : w.Q.LiesOver v.asIdeal := w.liesOver
  exact Ideal.IsMaximal.of_liesOver_isMaximal w.Q v.asIdeal

/-- The integer congruence alone gives both the exact isometry and the
action on every local integer, including fractions with unit denominator. -/
theorem power_action {σ : Gal(Ω/B)} (m : ℕ)
    (h : ∀ a : 𝓞 Ω, σ • a - a ^ m ∈ w.Q) :
    (∀ x : Ω, w.u (σ x) = w.u x) ∧
      ∀ x : Ω, w.u x ≤ 1 → w.u (σ x - x ^ m) < 1 := by
  have : Algebra.IsAlgebraic B Ω := w.algebraic
  have : (valuationPrime w.u).IsMaximal := w.maximal
  have hlocal : ∀ x : Ω, w.u x ≤ 1 → w.u (σ x - x ^ m) < 1 := by
    apply valuation_residue_pow w.u σ m
    intro a
    have ha := (w.mem_Q _).mp (h a)
    change w.u (algebraMap (𝓞 Ω) Ω (σ • a - a ^ m)) < 1 at ha
    rw [map_sub, map_pow] at ha
    exact ha
  exact ⟨valuation_isometry_of_residue_pow w.u σ m hlocal, hlocal⟩

/-- The second component is the input to the good-reduction inertia bound. -/
theorem inertia {σ : Gal(Ω/B)} (hσ : σ ∈ w.Q.inertia Gal(Ω/B)) :
    (∀ x : Ω, w.u (σ x) = w.u x) ∧
      ∀ x : Ω, w.u x ≤ 1 → w.u (σ x - x) < 1 := by
  have h : ∀ a : 𝓞 Ω, σ • a - a ^ (1 : ℕ) ∈ w.Q := by
    intro a
    rw [pow_one]
    exact hσ a
  simpa only [pow_one] using w.power_action (σ := σ) 1 h

/-- Arithmetic Frobenius, with the absolute norm of the base prime. -/
theorem frobenius {σ : Gal(Ω/B)} (hσ : AbsoluteFrobenius v w.Q σ) :
    (∀ x : Ω, w.u (σ x) = w.u x) ∧
      ∀ x : Ω, w.u x ≤ 1 → w.u (σ x - x ^ Ideal.absNorm v.asIdeal) < 1 := by
  refine w.power_action (σ := σ) (Ideal.absNorm v.asIdeal) ?_
  rw [Ideal.absNorm_eq_natCard]
  exact hσ

/-- Congruence and literal equality in the residue field of this valuation. -/
theorem residue_eq_iff (x y : w.u.valuationSubring) :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ w.u ((x : Ω) - (y : Ω)) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact w.u.mem_maximalIdeal_iff (a := x - y)

theorem residue_charP :
    CharP (IsLocalRing.ResidueField w.u.valuationSubring) (residuePrime v).1 := by
  constructor
  intro n
  rw [← map_natCast (IsLocalRing.residue w.u.valuationSubring) n,
    IsLocalRing.residue_eq_zero_iff, w.u.mem_maximalIdeal_iff]
  change w.u (w.u.valuationSubring.subtype (n : w.u.valuationSubring)) < 1 ↔ _
  rw [map_natCast, w.nat_lt_one_iff]

theorem inertia_residue {σ : Gal(Ω/B)} (hσ : σ ∈ w.Q.inertia Gal(Ω/B))
    (x : w.u.valuationSubring) :
    IsLocalRing.residue w.u.valuationSubring
      ⟨σ (x : Ω), ((w.inertia hσ).1 x).le.trans x.property⟩ = IsLocalRing.residue _ x :=
  (w.residue_eq_iff _ _).mpr ((w.inertia hσ).2 x x.property)

theorem frobenius_residue {σ : Gal(Ω/B)} (hσ : AbsoluteFrobenius v w.Q σ)
    (x : w.u.valuationSubring) :
    IsLocalRing.residue w.u.valuationSubring
      ⟨σ (x : Ω), ((w.frobenius hσ).1 x).le.trans x.property⟩ =
      IsLocalRing.residue _ x ^ Ideal.absNorm v.asIdeal := by
  rw [← map_pow, w.residue_eq_iff]
  change w.u (σ (x : Ω) - w.u.valuationSubring.subtype (x ^ Ideal.absNorm v.asIdeal)) < 1
  rw [map_pow]
  exact (w.frobenius hσ).2 x x.property

end ValuationBridge

variable {A : Type*} [Group A] {θ : Gal(Ω/B) →* A} {a : Bˣ}

theorem AbsoluteAwayAt.of_valuation_principal (w : ValuationBridge v Ω)
    (ha : w.u (algebraMap B Ω (a : B) - 1) < 1) : AbsoluteAwayAt θ a v := by
  apply Or.inl
  apply (w.lt_one_iff ((a : B) - 1)).mp
  rwa [map_sub, map_one]

/-- Supply the non-principal case of AbsoluteAwayAt entirely in the
language of one valuation. The Frobenius test is needed only at a nonunit. -/
theorem AbsoluteAwayAt.of_valuation (w : ValuationBridge v Ω)
    (hi : ∀ σ : Gal(Ω/B), (∀ x : Ω, w.u (σ x) = w.u x) →
      (∀ x : Ω, w.u x ≤ 1 → w.u (σ x - x) < 1) → θ σ = 1)
    (hf : w.u (algebraMap B Ω (a : B)) ≠ 1 →
      ∀ σ : Gal(Ω/B), (∀ x : Ω, w.u (σ x) = w.u x) →
        (∀ x : Ω, w.u x ≤ 1 → w.u (σ x - x ^ Ideal.absNorm v.asIdeal) < 1) →
          θ σ = 1) : AbsoluteAwayAt θ a v := by
  refine Or.inr ⟨w.Q, w.prime, w.liesOver, ?_, ?_⟩
  · intro σ hσ
    exact hi σ (w.inertia hσ).1 (w.inertia hσ).2
  · intro ha σ hσ
    exact hf (fun h => ha ((w.eq_one_iff (a : B)).mp h)) σ
      (w.frobenius hσ).1 (w.frobenius hσ).2

end ArtinProduct

end
end ArtinProductValuation

section ArtinProductPrecision

/-!
A character at level p^(r+k+1) supplies the absolute Artin character at
level p^(r+1). For odd p the kernel of reduction is the unique subgroup
of order p^k. It therefore absorbs every p-primary value annihilated by
an exponent a with p^(k+1) ∤ a, uniformly in r.
-/

noncomputable section

namespace ArtinProduct

variable (p r k : ℕ)

theorem precision_dvd : p ^ (r + 1) ∣ p ^ (r + k + 1) :=
  pow_dvd_pow p (Nat.succ_le_succ (Nat.le_add_right r k))

/-- Reduction from the working precision to the precision of the norm bound. -/
def precisionMap : (ZMod (p ^ (r + k + 1)))ˣ →* (ZMod (p ^ (r + 1)))ˣ :=
  ZMod.unitsMap (precision_dvd p r k)

section Reduction

variable [hprime : Fact p.Prime]

theorem precisionMap_val (x : (ZMod (p ^ (r + k + 1)))ˣ) :
    (precisionMap p r k x).val.val = x.val.val % (p ^ (r + 1)) := by
  change (x.val.cast : ZMod (p ^ (r + 1))).val = _
  rw [ZMod.cast_eq_val, ZMod.val_natCast]

theorem precisionMap_card_ker : Nat.card (precisionMap p r k).ker = p ^ k := by
  have hsurj : Function.Surjective (precisionMap p r k) :=
    ZMod.unitsMap_surjective (precision_dvd p r k)
  have hcard (i : ℕ) : Nat.card (ZMod (p ^ (i + 1)))ˣ = p ^ i * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ hprime.out]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (ZMod (p ^ (r + 1)))ˣ))
  rw [Subgroup.card_ker_mul_card_of_surjective hsurj, hcard (r + k), hcard r,
    pow_add p r k, mul_comm (p ^ r) (p ^ k), mul_assoc]

/-- For an odd prime, reduction kills exactly the elements of order dividing p^k. -/
theorem precisionMap_eq_one_iff (hp : 2 < p) (x : (ZMod (p ^ (r + k + 1)))ˣ) :
    precisionMap p r k x = 1 ↔ orderOf x ∣ p ^ k := by
  have : IsCyclic (ZMod (p ^ (r + k + 1)))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p hprime.out hp.ne' _
  change x ∈ (precisionMap p r k).ker ↔ _
  rw [← Subgroup.zpowers_le, IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers,
    precisionMap_card_ker]

end Reduction

section Character

variable {G : Type*} [Group G] (ρ : G →* (ZMod (p ^ (r + k + 1)))ˣ)

/-- First take the (p-1)-st power of ρ, then reduce its values modulo p^(r+1). -/
def precisionChar : G →* (ZMod (p ^ (r + 1)))ˣ :=
  (precisionMap p r k).comp (ρ ^ (p - 1))

theorem precisionChar_apply (σ : G) :
    precisionChar p r k ρ σ = precisionMap p r k ((ρ ^ (p - 1)) σ) := rfl

theorem precisionChar_open [TopologicalSpace G] [SeparatelyContinuousMul G]
    (ho : IsOpen (ρ.ker : Set G)) : IsOpen ((precisionChar p r k ρ).ker : Set G) := by
  refine Subgroup.isOpen_mono ?_ ho
  intro σ hσ
  change ρ σ = 1 at hσ
  change precisionChar p r k ρ σ = 1
  rw [precisionChar_apply, MonoidHom.pow_apply, hσ, one_pow, map_one]

variable [hprime : Fact p.Prime]

theorem precisionChar_pow : (precisionChar p r k ρ) ^ (p ^ r) = 1 := by
  apply MonoidHom.ext
  intro σ
  change (precisionChar p r k ρ σ) ^ (p ^ r) = 1
  rw [precisionChar_apply, MonoidHom.pow_apply, map_pow]
  exact pow_pred_primary hprime.out r (precisionMap p r k (ρ σ))

/-- Only the p-part of the annihilating exponent matters. -/
theorem precisionChar_eq_one_of_not_dvd (hp : 2 < p) (σ : G) {a : ℕ}
    (ha : ¬ p ^ (k + 1) ∣ a) (hpow : ((ρ ^ (p - 1)) σ) ^ a = 1) :
    precisionChar p r k ρ σ = 1 := by
  have hx : ((ρ ^ (p - 1)) σ) ^ (p ^ (r + k)) = 1 :=
    pow_pred_primary hprime.out (r + k) (ρ σ)
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hprime.out).mp (orderOf_dvd_of_pow_eq_one hx)
  have hd := orderOf_dvd_of_pow_eq_one hpow
  rw [hi] at hd
  have hik : i ≤ k := by
    by_contra! hki
    exact ha ((pow_dvd_pow p (show k + 1 ≤ i from hki)).trans hd)
  rw [precisionChar_apply, precisionMap_eq_one_iff p r k hp, hi]
  exact pow_dvd_pow p hik

/-- An exponent smaller than p^(k+1) can contain factors of p. -/
theorem precisionChar_eq_one (hp : 2 < p) (σ : G) {a : ℕ}
    (ha : 0 < a) (hlt : a < p ^ (k + 1)) (hpow : ((ρ ^ (p - 1)) σ) ^ a = 1) :
    precisionChar p r k ρ σ = 1 :=
  precisionChar_eq_one_of_not_dvd p r k ρ hp σ
    (fun hd => hlt.not_ge (Nat.le_of_dvd ha hd)) hpow

end Character

/-- Descend the absolute action on primitive roots at a single automorphism.
The result applies in particular to Ω = AlgebraicClosure ℚ with its given B-algebra. -/
theorem precisionChar_root [Fact p.Prime] {B Ω : Type*} [Field B] [Field Ω]
    [CharZero Ω] [IsAlgClosed Ω] [Algebra B Ω]
    (ρ : Gal(Ω/B) →* (ZMod (p ^ (r + k + 1)))ˣ) (σ : Gal(Ω/B))
    (h : ∀ ξ : Ω, IsPrimitiveRoot ξ (p ^ (r + k + 1)) →
      (σ ^ (p - 1)) ξ = ξ ^ ((ρ ^ (p - 1)) σ).val.val)
    (ζ : Ω) (hζ : IsPrimitiveRoot ζ (p ^ (r + 1))) :
    (σ ^ (p - 1)) ζ = ζ ^ (precisionChar p r k ρ σ).val.val := by
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (p ^ (r + k + 1))
  have hz := (hζ.pow_eq_one_iff_dvd _).mpr (precision_dvd p r k)
  obtain ⟨i, _, hi⟩ := hξ.eq_pow_of_pow_eq_one hz
  have he : (σ ^ (p - 1)) ζ = ζ ^ ((ρ ^ (p - 1)) σ).val.val := by
    rw [← hi, map_pow, h ξ hξ, pow_right_comm]
  rw [he, precisionChar_apply, precisionMap_val]
  exact pow_eq_pow_mod _ hζ.pow_eq_one

end ArtinProduct

end
end ArtinProductPrecision

section ArtinProductDescent

/-!
Pass a character with open kernel to its finite abelian field of
definition. The ambient Galois extension may be an algebraic closure.
-/

namespace ArtinProduct

variable {B Ω A : Type*} [Field B] [Field Ω] [Algebra B Ω] [CommGroup A]

/-- A finite collection of algebraic coordinates may be used via the
finite extension E/B generated by those coordinates. -/
theorem kernel_open_of_fixing (φ : Gal(Ω/B) →* A) (E : IntermediateField B Ω)
    [FiniteDimensional B E] (h : E.fixingSubgroup ≤ φ.ker) :
    IsOpen (φ.ker : Set Gal(Ω/B)) :=
  Subgroup.isOpen_mono h E.fixingSubgroup_isOpen

theorem kernel_open_of_continuous [TopologicalSpace A] [DiscreteTopology A]
    (φ : Gal(Ω/B) →* A) (h : Continuous φ) : IsOpen (φ.ker : Set Gal(Ω/B)) :=
  (isOpen_discrete ({1} : Set A)).preimage h

/-- The character descends faithfully to F = Ω^(ker φ). The final
identity transfers character computations along the actual restriction. -/
theorem descend_character [NumberField B] [IsGalois B Ω] (φ : Gal(Ω/B) →* A)
    (ho : IsOpen (φ.ker : Set Gal(Ω/B))) :
    let F := IntermediateField.fixedField φ.ker
    NumberField F ∧ IsAbelianGalois B F ∧
      ∃ ψ : Gal(F/B) →* A, Function.Injective ψ ∧
        ∀ σ : Gal(Ω/B), ψ (σ.restrictNormal F) = φ σ := by
  intro F
  let H : ClosedSubgroup Gal(Ω/B) := ⟨φ.ker, φ.ker.isClosed_of_isOpen ho⟩
  letI : H.toSubgroup.Normal := MonoidHom.normal_ker φ
  have hfix : F.fixingSubgroup = φ.ker := InfiniteGalois.fixingSubgroup_fixedField H
  letI : FiniteDimensional B F := (InfiniteGalois.isOpen_iff_finite F).mp (by
    rw [hfix]
    exact ho)
  let e : Gal(Ω/B) ⧸ φ.ker ≃* Gal(F/B) := InfiniteGalois.normalAutEquivQuotient H
  let ψ : Gal(F/B) →* A := (QuotientGroup.kerLift φ).comp e.symm.toMonoidHom
  have hi : Function.Injective ψ := (QuotientGroup.kerLift_injective φ).comp e.symm.injective
  haveI : IsMulCommutative Gal(F/B) := .of_comm fun σ τ => hi (by
    rw [map_mul, map_mul, mul_comm])
  refine ⟨NumberField.of_module_finite B F, { }, ψ, hi, ?_⟩
  intro σ
  have he : e (QuotientGroup.mk σ) = σ.restrictNormal F :=
    InfiniteGalois.normalAutEquivQuotient_apply H σ
  rw [← he]
  exact (congrArg (QuotientGroup.kerLift φ) (e.symm_apply_apply (QuotientGroup.mk σ))).trans
    (QuotientGroup.kerLift_mk φ σ)

end ArtinProduct

end ArtinProductDescent
