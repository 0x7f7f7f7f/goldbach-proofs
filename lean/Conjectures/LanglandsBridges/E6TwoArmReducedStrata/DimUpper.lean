import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common

noncomputable section
open scoped Classical
namespace ETS

open MvPolynomial

-- Incomparability makes contraction along an integral extension strictly monotone.
private theorem krull_le_integral {B A : Type} [CommRing B] [CommRing A]
    (f : B →+* A) (hf : f.IsIntegral) : ringKrullDim A ≤ ringKrullDim B := by
  let _ : Algebra B A := f.toAlgebra
  have : Algebra.IsIntegral B A := ⟨hf⟩
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f)
  intro p q hpq
  exact Ideal.IsIntegral.under_lt_under (R := B)
    ((PrimeSpectrum.asIdeal_lt_asIdeal p q).mpr hpq)

private theorem krull_le_nat {k A : Type} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] {n : ℕ} (hn : Algebra.trdeg k A ≤ n) :
    ringKrullDim A ≤ n := by
  cases subsingleton_or_nontrivial A with
  | inl h => rw [ringKrullDim_eq_bot_of_subsingleton]; exact bot_le
  | inr h =>
    obtain ⟨s, f, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
    have ht := (trdeg_le_of_injective f hinj).trans hn
    rw [trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fin] at ht
    have hs : s ≤ n := by exact_mod_cast ht
    refine (krull_le_integral f.toRingHom hint).trans ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_fin]
    exact_mod_cast hs

variable {k I H : Type} [Field k]

private theorem finiteType_bounded {S : Set (I → k)} (hs : bounded S) :
    Algebra.FiniteType k (MvPolynomial I k ⧸ vanishingIdeal k S) := by
  obtain ⟨F, hF⟩ := hs
  let q := Ideal.Quotient.mkₐ k (vanishingIdeal k S)
  let u := q.comp (rename (Subtype.val : F → I))
  let z : I → MvPolynomial F k := fun i => if h : i ∈ F then X ⟨i,h⟩ else 0
  have hu : u.comp (aeval z) = q := by
    ext i
    simp only [AlgHom.comp_apply, aeval_X, u, z]
    split
    · rw [rename_X]
    · next hi =>
        rw [map_zero, map_zero, eq_comm]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [mem_vanishingIdeal_iff]
        intro x hx
        rw [aeval_X]
        exact of_not_not fun h => hi (hF x hx i h)
  apply Algebra.FiniteType.of_surjective u
  intro a
  obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective k (vanishingIdeal k S) a
  exact ⟨aeval z p, (DFunLike.congr_fun hu p).trans hp⟩

private theorem trdeg_frac [Finite H] :
    Algebra.trdeg k (FractionRing (MvPolynomial H k)) = Nat.card H := by
  have : Algebra.IsAlgebraic (MvPolynomial H k) (FractionRing (MvPolynomial H k)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial H k))
  have hb := (IsTranscendenceBasis.mvPolynomial H k).algebraMap_comp
    (A := FractionRing (MvPolynomial H k))
  let _ := Fintype.ofFinite H
  rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Nat.card_eq_fintype_card]

private theorem trdeg_quotient_le {A F : Type} [CommRing A] [CommRing F]
    [Algebra k A] [Algebra k F] (f : A →ₐ[k] F) {J : Ideal A}
    (h : RingHom.ker f ≤ J) : Algebra.trdeg k (A ⧸ J) ≤ Algebra.trdeg k F := by
  exact (trdeg_le_of_surjective (Ideal.Quotient.factorₐ k h)
    (Ideal.Quotient.factor_surjective h)).trans
    (trdeg_le_of_injective (Ideal.kerLiftAlg f) (Ideal.kerLiftAlg_injective f))

-- Use the same numerator and denominator before and after evaluation.
-- The denominator stays nonzero at the chosen parameter point.
private theorem eval_fraction_zero {A F : Type} [CommRing A] [Field F]
    [Algebra k A] [Algebra k F] (v : A →ₐ[k] F) (hv : Function.Injective v)
    (ρ : A →ₐ[k] k) (p q : I → A) (x : I → k)
    (hx : ∀ i, ρ (q i) ≠ 0 ∧ x i = ρ (p i) / ρ (q i)) (r : MvPolynomial I k)
    (hr : aeval (fun i => v (p i) / v (q i)) r = 0) : aeval x r = 0 := by
  have hzero {a : A} (ha : v a = 0) : a = 0 := hv (ha.trans (map_zero v).symm)
  have hn {a : A} (ha : ρ a ≠ 0) : v a ≠ 0 := fun h => ha (by rw [hzero h, map_zero])
  suffices ∃ a b : A, ρ b ≠ 0 ∧ aeval (fun i => v (p i) / v (q i)) r = v a / v b ∧
      aeval x r = ρ a / ρ b by
    obtain ⟨a, b, hb, h1, h2⟩ := this
    have ha := hzero ((div_eq_zero_iff.mp (h1.symm.trans hr)).resolve_right (hn hb))
    rw [h2, ha, map_zero, zero_div]
  clear hr
  induction r using MvPolynomial.induction_on with
  | C a =>
    refine ⟨algebraMap k A a, 1, ?_, ?_, ?_⟩
    · rw [map_one]
      exact one_ne_zero
    · rw [aeval_C, v.commutes, map_one, div_one]
    · rw [aeval_C, ρ.commutes, map_one, div_one]
  | add r s h₁ h₂ =>
    obtain ⟨a, b, hb, h1, h2⟩ := h₁
    obtain ⟨c, d, hd, h3, h4⟩ := h₂
    refine ⟨a * d + b * c, b * d, ?_, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero hb hd
    · rw [map_add, h1, h3, div_add_div _ _ (hn hb) (hn hd), map_add, map_mul,
        map_mul, map_mul]
    · rw [map_add, h2, h4, div_add_div _ _ hb hd, map_add, map_mul, map_mul, map_mul]
  | mul_X r i h =>
    obtain ⟨a, b, hb, h1, h2⟩ := h
    refine ⟨a * p i, b * q i, ?_, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero hb (hx i).1
    · rw [map_mul, h1, aeval_X, div_mul_div_comm, map_mul, map_mul]
    · rw [map_mul, h2, aeval_X, (hx i).2, div_mul_div_comm, map_mul, map_mul]

-- The coordinate algebra is a quotient of the image of rational substitution.
-- Its transcendence degree therefore bounds the normalization dimension.
theorem dim_param_le {k I H : Type} [Field k] [Infinite k] [Finite H]
    {S : Set (I → k)} {T : Set (H → k)} {g : (H → k) → I → k}
    (hs : bounded S) (hg : regular T g) (cov : ∀ x ∈ S, ∃ y ∈ T, g y = x) :
    dim S ≤ ↑(Nat.card H) := by
  have := finiteType_bounded hs
  apply krull_le_nat (k := k)
  choose p q h using hg
  let v := IsScalarTower.toAlgHom k (MvPolynomial H k) (FractionRing (MvPolynomial H k))
  let f : MvPolynomial I k →ₐ[k] FractionRing (MvPolynomial H k) :=
    aeval fun i => v (p i) / v (q i)
  rw [← trdeg_frac (k := k)]
  apply trdeg_quotient_le f
  intro r hr
  rw [mem_vanishingIdeal_iff]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := cov x hx
  exact eval_fraction_zero v (IsFractionRing.injective _ _) (aeval y) p q
    (g y) (fun i => h i y hy) r hr

end ETS
