import Mathlib
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspField
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ModularPolynomial

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.CuspAtLevel in the Goldbach archive (Apache-2.0).

section CuspBadEmbeddings

/-!
Trace and norm at an explicit full set of embeddings. Removing the
distinguished embedding from a product preserves integrality.
-/

noncomputable section

open IntermediateField Module

namespace CuspBad

variable {K L : Type*} [Field K] [Field L]

theorem agree [Algebra ℚ K] (s t : K →+* L) {x : K} (h : s x = t x) (a : ℚ⟮x⟯) :
    s (a : K) = t (a : K) := by
  obtain ⟨z, hz⟩ := a
  change s z = t z
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    have : z = x := hz
    rw [this, h]
  | algebraMap q =>
    have he : s.comp (algebraMap ℚ K) = t.comp (algebraMap ℚ K) := Subsingleton.elim ..
    exact DFunLike.congr_fun he q
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]

variable (F : Type*) [Field F] [Algebra F K] [FiniteDimensional F K]
  [Algebra.IsSeparable F K]

/-- A cardinality check suffices to compute the field trace and norm
in an arbitrary common target, which need not be algebraically closed. -/
theorem trace_norm_at {I : Type*} [Fintype I] (s : K →+* L) (b : I → K →+* L)
    (hinj : Function.Injective b) (hcard : Fintype.card I = finrank F K)
    (hbase : ∀ i (a : F), b i (algebraMap F K a) = s (algebraMap F K a)) (z : K) :
    s (algebraMap F K (Algebra.trace F K z)) = ∑ i, b i z ∧
    s (algebraMap F K (Algebra.norm F z)) = ∏ i, b i z := by
  classical
  let j := algebraMap L (AlgebraicClosure L)
  letI : Algebra F (AlgebraicClosure L) := (j.comp (s.comp (algebraMap F K))).toAlgebra
  let σ (i : I) : K →ₐ[F] AlgebraicClosure L :=
    { j.comp (b i) with commutes' := fun a => congrArg j (hbase i a) }
  have hi : Function.Injective σ := by
    intro i k he
    apply hinj
    ext a
    exact j.injective (DFunLike.congr_fun he a)
  have hb : Function.Bijective σ := hi.bijective_of_nat_card_le (by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AlgHom.card, hcard])
  let e := Equiv.ofBijective σ hb
  constructor
  · apply j.injective
    change algebraMap F (AlgebraicClosure L) (Algebra.trace F K z) = _
    rw [trace_eq_sum_embeddings (AlgebraicClosure L), ← Equiv.sum_comp e, map_sum]
    <;> rfl
  · apply j.injective
    change algebraMap F (AlgebraicClosure L) (Algebra.norm F z) = _
    rw [Algebra.norm_eq_prod_embeddings F (AlgebraicClosure L), ← Equiv.prod_comp e, map_prod]
    <;> rfl

/-- The identity embedding is a factor even when several images of z agree. -/
theorem integral_off_diagonal {A : Type*} [CommRing A] [Algebra A F] [Algebra A K]
    [IsScalarTower A F K] {z : K} (hz : IsIntegral A z) :
    IsIntegral A (algebraMap F K (Algebra.trace F K z) - z) ∧
    IsIntegral A (algebraMap F K (Algebra.norm F z) / z) := by
  classical
  constructor
  · exact ((Algebra.isIntegral_trace (L := F) hz).algebraMap).sub hz
  by_cases hn : z = 0
  · rw [hn, div_zero]
    exact isIntegral_zero
  let E := AlgebraicClosure K
  let ι := IsScalarTower.toAlgHom F K E
  have hι : ι z ≠ 0 := fun h => hn (ι.injective (h.trans (map_zero ι).symm))
  apply (isIntegral_algebraMap_iff (B := E)).mp
  rw [map_div₀, ← IsScalarTower.algebraMap_apply F K E, Algebra.norm_eq_prod_embeddings F E,
    ← Finset.prod_erase_mul _ (fun σ : K →ₐ[F] E => σ z) (Finset.mem_univ ι)]
  change IsIntegral A ((_ * ι z) / ι z)
  rw [mul_div_cancel_right₀ _ hι]
  exact IsIntegral.prod _ fun σ _ => hz.map (σ.restrictScalars A)

end CuspBad

end
end CuspBadEmbeddings

section CuspBadOperators

/-!
The reverse bad-prime correspondence. First delete the identity from
trace or norm over ℚ(x), then exchange the two coordinates.
-/

noncomputable section

open CuspField IntermediateField PrincipalPart
open scoped LaurentSeries IntermediateField.algebraAdjoinAdjoin

namespace CuspBad

variable {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [NeZero p] (D : Model p K)

def baseTrace (z : K) : K :=
  algebraMap ℚ⟮D.x⟯ K (Algebra.trace ℚ⟮D.x⟯ K z)

def baseNorm (z : K) : K :=
  algebraMap ℚ⟮D.x⟯ K (Algebra.norm ℚ⟮D.x⟯ z)

/-- S_p f = Tr(f)(y) - f(y,x). -/
def trace : K →ₗ[ℚ] K :=
  AddMonoidHom.toRatLinearMap
    { toFun := fun z => D.w (baseTrace D z - z)
      map_zero' := by simp [baseTrace]
      map_add' := by
        intro u v
        simp only [baseTrace, map_add, map_sub]
        abel }

/-- P_p f = Nm(f)(y) / f(y,x), extended by zero. -/
def norm : K →*₀ K where
  toFun z := D.w (baseNorm D z / z)
  map_zero' := by simp
  map_one' := by simp [baseNorm]
  map_mul' u v := by
    simp only [baseNorm, map_mul, map_div₀, div_mul_div_comm]

theorem trace_apply (z : K) : trace D z = D.w (baseTrace D z) - D.w z :=
  map_sub D.w _ _

theorem norm_apply (z : K) : norm D z = D.w (baseNorm D z) / D.w z :=
  map_div₀ D.w _ _

theorem other_trace (z : K) : D.other (trace D z) = D.e (baseTrace D z) - D.e z := by
  rw [D.other_apply, trace_apply, map_sub, D.involutive _, D.involutive _, map_sub]

theorem other_norm (z : K) : D.other (norm D z) = D.e (baseNorm D z) / D.e z := by
  rw [D.other_apply, norm_apply, map_div₀, D.involutive _, D.involutive _, map_div₀]

theorem base_other (a : ℚ⟮D.x⟯) : D.other (a : K) = dilate p (D.e (a : K)) :=
  agree D.other.toRingHom ((dilate p).comp D.e.toRingHom) (x := D.x)
    (D.other_x.trans D.hy) a

theorem trace_eq (z : K) :
    D.e (trace D z) = dilate p (D.e z) + dilate p (D.other (trace D z)) - D.other z := by
  have hb : D.other (baseTrace D z) = dilate p (D.e (baseTrace D z)) :=
    base_other D (Algebra.trace ℚ⟮D.x⟯ K z)
  rw [other_trace, map_sub, trace_apply, map_sub]
  change D.other (baseTrace D z) - D.other z = _
  rw [hb]
  abel

theorem norm_eq (z : K) :
    D.e (norm D z) = dilate p (D.e (baseNorm D z)) / D.other z := by
  rw [norm_apply, map_div₀]
  change D.other (baseNorm D z) / D.other z = _
  exact congrArg (· / D.other z) (base_other D (Algebra.norm ℚ⟮D.x⟯ z))

variable (r : Relation p D.x D.y)

include r

theorem integral {z : K} (hz : z ∈ D.R) : trace D z ∈ D.R ∧ norm D z ∈ D.R := by
  have := r.finite D.gen
  have : CharZero ℚ⟮D.x⟯ := Algebra.charZero_of_charZero ℚ _
  have hi : IsIntegral (Algebra.adjoin ℚ {D.x}) z := hz
  obtain ⟨ht, hn⟩ := integral_off_diagonal ℚ⟮D.x⟯ hi
  exact ⟨D.w_mem r ht, D.w_mem r hn⟩

end CuspBad

end
end CuspBadOperators

section CuspBadSeries

/-!
The p+1 embeddings above x = J(T^p). Their values on y have orders
-p² and -1. The p order -1 branches have distinct leading coefficients.
-/

noncomputable section

open CuspField LaurentSeries PrincipalPart
open PhiPrime (ζ ζ_pow)

namespace CuspBad

def complexify : ℚ⸨X⸩ →+* ℂ⸨X⸩ := LaurentSeries.mapRingHom (algebraMap ℚ ℂ)

theorem order_complexify (f : ℚ⸨X⸩) : (complexify f).order = f.order :=
  LaurentSeries.order_mapRingHom (algebraMap ℚ ℂ).injective f

variable {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [NeZero p] (D : Model p K)

def source : K →+* ℂ⸨X⸩ :=
  (substXPow p (R := ℂ)).toRingHom.comp (complexify.comp D.e.toRingHom)

def branch : Option (ZMod p) → K →+* ℂ⸨X⸩
  | none => source D
  | some b => (rescale (ζ p b)).toRingHom.comp (complexify.comp D.other.toRingHom)

theorem source_apply (z : K) :
    source D z = substXPow p (complexify (D.e z)) := rfl

theorem branch_none (z : K) :
    branch D none z = substXPow p (complexify (D.e z)) := rfl

theorem branch_some (b : ZMod p) (z : K) :
    branch D (some b) z = rescale (ζ p b) (complexify (D.other z)) := rfl

theorem scaled_y : complexify (D.e D.y) = substXPow p (complexify (D.e D.x)) := by
  rw [D.hy]
  exact LaurentSeries.mapRingHom_substXPow p (algebraMap ℚ ℂ) (D.e D.x)

theorem branch_x (i : Option (ZMod p)) : branch D i D.x = source D D.x := by
  cases i with
  | none => rfl
  | some b =>
    rw [branch_some, D.other_x, scaled_y, PhiPrime.rescale_substXPow p _ (ζ_pow p b),
      source_apply]

theorem first_start : StartsWith (complexify (D.e D.x)) (-1) 1 := by
  simpa only [complexify, Nat.cast_one, map_one] using
    (startsWith_of_integral D.hx).map (algebraMap ℚ ℂ)

theorem large_start : StartsWith (branch D none D.y) (-((p : ℤ) ^ 2)) 1 := by
  rw [branch_none, scaled_y]
  simpa [pow_two] using ((first_start D).substXPow p).substXPow p

theorem small_start (b : ZMod p) :
    StartsWith (branch D (some b) D.y) (-1) ((ZMod.stdAddChar b)⁻¹) := by
  rw [branch_some, D.other_y]
  simpa using (first_start D).rescale_unit (ζ p b)

theorem branch_y_injective : Function.Injective (fun i => branch D i D.y) := by
  have hp : 1 < (p : ℤ) := by exact_mod_cast D.hp
  have hlt : -((p : ℤ) ^ 2) < -1 := by nlinarith
  have hne (b : ZMod p) : branch D none D.y ≠ branch D (some b) D.y := by
    intro h
    have he := (large_start D).coeff_eq
    rw [h, (small_start D b).eq_zero _ hlt] at he
    exact zero_ne_one he
  rintro (_ | i) (_ | j) h
  · rfl
  · exact (hne j h).elim
  · exact (hne i h.symm).elim
  · have he := congrArg (fun f : ℂ⸨X⸩ => f.coeff (-1)) h
    change (branch D (some i) D.y).coeff (-1) = (branch D (some j) D.y).coeff (-1) at he
    rw [(small_start D i).coeff_eq, (small_start D j).coeff_eq] at he
    exact congrArg some (ZMod.injective_stdAddChar (inv_injective he))

theorem branch_injective : Function.Injective (branch D) :=
  fun _ _ h => branch_y_injective D (DFunLike.congr_fun h D.y)

end CuspBad

end
end CuspBadSeries

section CuspBadExpansion

/-!
An off-diagonal trace/product identity valid in any splitting field.
At the second cusp the remaining p branches are rotations of one series.
-/

noncomputable section

open CuspField IntermediateField LaurentSeries
open PhiPrime (ζ ζ_pow)

namespace CuspBad

variable {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [NeZero p]
  (D : Model p K) (r : Relation p D.x D.y)

include r

/-- The branch labelled none is the distinguished (backtracking) one. -/
theorem full_spec {I L : Type*} [Fintype I] [Field L] (b : Option I → K →+* L)
    (hi : Function.Injective b) (hc : Fintype.card I = p)
    (hx : ∀ i, b i D.x = b none D.x) (z : K) :
    b none (baseTrace D z) = b none z + ∑ i, b (some i) z ∧
    b none (baseNorm D z) = b none z * ∏ i, b (some i) z := by
  have := r.finite D.gen
  have : CharZero ℚ⟮D.x⟯ := Algebra.charZero_of_charZero ℚ _
  have h := trace_norm_at ℚ⟮D.x⟯ (b none) b hi
    (by rw [Fintype.card_option, hc, D.degree_x r])
    (fun i a => agree (b i) (b none) (x := D.x) (hx i) a) z
  simpa only [baseTrace, baseNorm, Fintype.sum_option, Fintype.prod_option] using h

/-- A local chart s labels the diagonal by s ∘ w. Even for z = 0 the
deleted product is defined, since p is positive. -/
theorem deleted_spec {I L : Type*} [Fintype I] [Field L] (s : K →+* L)
    (b : Option I → K →+* L) (hi : Function.Injective b) (hc : Fintype.card I = p)
    (hx : ∀ i, b i D.x = b none D.x) (hdiag : ∀ t, b none t = s (D.w t)) (z : K) :
    s (trace D z) = ∑ i, b (some i) z ∧ s (norm D z) = ∏ i, b (some i) z := by
  obtain ⟨ht, hn⟩ := full_spec D r b hi hc hx z
  constructor
  · rw [trace_apply, map_sub, ← hdiag, ← hdiag, ht, add_sub_cancel_left]
  · by_cases hz : z = 0
    · obtain ⟨i⟩ : Nonempty I := Fintype.card_pos_iff.mp (hc.symm ▸ NeZero.pos p)
      rw [hz, map_zero, map_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (map_zero (b (some i)))).symm
    have hne : b none z ≠ 0 := fun h => hz ((b none).injective (h.trans (map_zero _).symm))
    rw [norm_apply, map_div₀, ← hdiag, ← hdiag, hn, mul_div_cancel_left₀ _ hne]

theorem base_expansions (z : K) :
    source D (baseTrace D z) = source D z +
      ∑ b : ZMod p, rescale (ζ p b) (complexify (D.other z)) ∧
    source D (baseNorm D z) = source D z *
      ∏ b : ZMod p, rescale (ζ p b) (complexify (D.other z)) :=
  full_spec D r (branch D) (branch_injective D) (ZMod.card p) (branch_x D) z

theorem expansions (z : K) :
    substXPow p (complexify (D.other (trace D z))) =
      ∑ b : ZMod p, rescale (ζ p b) (complexify (D.other z)) ∧
    substXPow p (complexify (D.other (norm D z))) =
      ∏ b : ZMod p, rescale (ζ p b) (complexify (D.other z)) := by
  let s := (source D).comp D.w.toAlgHom.toRingHom
  have he : ∀ t, branch D none t = s (D.w t) := by
    intro t
    change source D t = source D (D.w (D.w t))
    rw [D.involutive t]
  exact deleted_spec D r s (branch D) (branch_injective D) (ZMod.card p) (branch_x D) he z

theorem other_trace_coeff (z : K) (n : ℤ) :
    (D.other (trace D z)).coeff n = (p : ℚ) * (D.other z).coeff (p * n) := by
  have he (b : ZMod p) (G : ℂ⸨X⸩) :
      (rescale (ζ p b) G).coeff (p * n) = G.coeff (p * n) := by
    change ↑(ζ p b ^ ((p : ℤ) * n)) * G.coeff (p * n) = _
    rw [zpow_mul, zpow_natCast, ζ_pow, one_zpow, Units.val_one, one_mul]
  apply (algebraMap ℚ ℂ).injective
  rw [map_mul, map_natCast, ← coeff_mapRingHom, ← coeff_mapRingHom]
  change (complexify (D.other (trace D z))).coeff n =
    (p : ℂ) * (complexify (D.other z)).coeff (p * n)
  rw [← coeff_substXPow p _ n, (expansions D r z).1, HahnSeries.coeff_sum]
  simp only [he, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

end CuspBad

end
end CuspBadExpansion

section CuspBadNorm

/-!
Orders of the deleted norm at the two cusps. The second cusp contributes
(p - 1) ord_{o'}(f) at the first cusp for a general principal divisor.
-/

noncomputable section

open CuspField IntermediateField LaurentSeries
open PhiPrime (ζ)

namespace CuspBad

variable {p : ℕ} [NeZero p]

private theorem scale_order {L : Type*} [Field L] (p : ℕ) [NeZero p] (F : L⸨X⸩) :
    (substXPow p F).order = (p : ℤ) * F.order := by
  by_cases hf : F = 0
  · simp [hf]
  exact ((startsWith_order F).substXPow p).order_eq (mt HahnSeries.coeff_order_eq_zero.mp hf)

private theorem rotations_order {F G : ℂ⸨X⸩}
    (h : substXPow p G = ∏ b : ZMod p, rescale (ζ p b) F) : G.order = F.order := by
  by_cases hf : F = 0
  · have hz : G = 0 := by
      apply (substXPow p (R := ℂ)).injective
      rw [map_zero]
      change substXPow p G = 0
      rw [h, hf]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (map_zero (rescale (ζ p 0)))
    simp [hf, hz]
  have hc : F.coeff F.order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.mp hf
  let c (b : ZMod p) : ℂ := ↑(ζ p b ^ F.order) * F.coeff F.order
  have hs (b : ZMod p) (_ : b ∈ Finset.univ) :
      StartsWith (rescale (ζ p b) F) F.order (c b) :=
    (startsWith_order F).rescale_unit (ζ p b)
  have hprod : StartsWith (substXPow p G) ((p : ℤ) * F.order) (∏ b, c b) := by
    rw [h]
    simpa only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] using
      StartsWith.prod hs
  apply mul_left_cancel₀ (NeZero.ne (p : ℤ))
  rw [← scale_order]
  exact hprod.order_eq (Finset.prod_ne_zero_iff.mpr fun b _ => mul_ne_zero (Units.ne_zero _) hc)

variable {K : Type*} [Field K] [Algebra ℚ K] (D : Model p K) (r : Relation p D.x D.y)

private theorem ord_quotient (P : Curve.Place ℚ K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    P.ord (a / b) = P.ord a - P.ord b :=
  P.1.ord_div ha hb

theorem ord_swap (z : K) : D.o.ord (D.w z) = D.o'.ord z :=
  (D.at_o.order_map _).symm.trans (D.at_other.order_map z)

theorem other_baseNorm_ord (z : K) :
    D.o'.ord (baseNorm D z) = (p : ℤ) * D.o.ord (baseNorm D z) := by
  have h : D.other (baseNorm D z) = PrincipalPart.dilate p (D.e (baseNorm D z)) :=
    base_other D (Algebra.norm ℚ⟮D.x⟯ z)
  rw [← D.at_other.order_map, h, ← D.at_o.order_map]
  exact scale_order p _

include r

theorem other_norm_ord (z : K) : D.o'.ord (norm D z) = D.o'.ord z := by
  have h := rotations_order (expansions D r z).2
  rwa [order_complexify, order_complexify, D.at_other.order_map, D.at_other.order_map] at h

theorem baseNorm_ne_zero {z : K} (hz : z ≠ 0) : baseNorm D z ≠ 0 := by
  have := r.finite D.gen
  have h : Algebra.norm ℚ⟮D.x⟯ z ≠ 0 := Algebra.norm_ne_zero_iff.mpr hz
  intro he
  exact h ((algebraMap ℚ⟮D.x⟯ K).injective (he.trans (map_zero _).symm))

theorem baseNorm_ord (z : K) : D.o.ord (baseNorm D z) = D.o.ord z + D.o'.ord z := by
  have := r.finite D.gen
  by_cases hz : z = 0
  · simp [hz, baseNorm]
  have h := other_norm_ord D r z
  rw [← ord_swap D (norm D z)] at h
  have he : D.w (norm D z) = baseNorm D z / z := D.involutive _
  rw [he, ord_quotient D.o (baseNorm_ne_zero D r hz) hz] at h
  omega

theorem norm_ord (z : K) :
    D.o.ord (norm D z) =
      (p : ℤ) * D.o.ord z + ((p : ℤ) - 1) * D.o'.ord z := by
  by_cases hz : z = 0
  · simp [hz]
  have hn : D.w (baseNorm D z) ≠ 0 :=
    fun h => baseNorm_ne_zero D r hz (D.w.injective (h.trans (map_zero _).symm))
  have hw : D.w z ≠ 0 := fun h => hz (D.w.injective (h.trans (map_zero _).symm))
  rw [norm_apply, ord_quotient D.o hn hw, ord_swap, ord_swap, other_baseNorm_ord, baseNorm_ord D r]
  ring

theorem norm_ord_of_unit {z : K} (hu : D.o'.ord z = 0) :
    D.o.ord (norm D z) = (p : ℤ) * D.o.ord z := by
  rw [norm_ord D r, hu, mul_zero, add_zero]

end CuspBad

end
end CuspBadNorm

section CuspBad

/-!
The reverse trace acts by pure dilation on the principal part of every
one-cusp function. Its transpose is the forward U_p on sequences.
-/

noncomputable section

open CuspField PrincipalPart
open scoped LaurentSeries

namespace CuspBad

variable {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [NeZero p] (D : Model p K)
  (r : Relation p D.x D.y)

def embedIndex (p : ℕ) [NeZero p] : ℕ ↪ ℕ := ⟨upIndex p, upIndex_injective p⟩

theorem pp_dilate (p : ℕ) [NeZero p] (F : ℚ⸨X⸩) :
    pp (dilate p F) = (pp F).embDomain (embedIndex p) := by
  ext i
  by_cases hi : p ∣ i + 1
  · obtain ⟨k, hk⟩ := hi
    cases k with
    | zero => simp at hk
    | succ k =>
      have he : i = embedIndex p k := Nat.succ.inj (hk.trans (upIndex_succ p k).symm)
      rw [he, Finsupp.embDomain_apply_self]
      exact pp_dilate_upIndex p F k
  · have h : i ∉ Set.range (embedIndex p) := by
      rintro ⟨k, rfl⟩
      exact hi ⟨k + 1, upIndex_succ p k⟩
    rw [Finsupp.embDomain_of_notMem_range _ _ _ h, pp_apply]
    exact coeff_dilate_zero (by simpa only [dvd_neg, Int.natCast_dvd_natCast] using hi)

theorem pair_dilate {L : Type*} [Field L] [CharZero L] (p : ℕ) [NeZero p]
    (F : ℚ⸨X⸩) (a : ℕ → L) : pair (dilate p F) a = pair F (up p a) := by
  rw [pair, pp_dilate]
  exact Finsupp.sum_embDomain

include r

theorem trace_coeff (z : K) (n : ℤ) :
    (D.e (trace D z)).coeff n = (dilate p (D.e z)).coeff n +
      ((if (p : ℤ) ∣ n then (p : ℚ) else 0) - 1) * (D.other z).coeff n := by
  rw [trace_eq, HahnSeries.coeff_sub, HahnSeries.coeff_add]
  by_cases hd : (p : ℤ) ∣ n
  · rw [if_pos hd]
    obtain ⟨k, rfl⟩ := hd
    rw [coeff_dilate p (D.other (trace D z)), other_trace_coeff D r]
    ring
  · rw [if_neg hd, coeff_dilate_zero (f := D.other (trace D z)) hd]
    ring

theorem trace_regular_other {z : K} (hz : PoleLE (D.other z) 0) :
    PoleLE (D.other (trace D z)) 0 := by
  intro n hn
  have hn' : n < 0 := by simpa using hn
  have hneg : (p : ℤ) * n < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast NeZero.pos p) hn'
  rw [other_trace_coeff D r, hz _ (by simpa using hneg), mul_zero]

theorem affine {z : K} (hz : z ∈ D.o.affineRing) :
    trace D z ∈ D.o.affineRing ∧ norm D z ∈ D.o.affineRing := by
  obtain ⟨hi, hr⟩ := (D.affine_iff_integral r).mp hz
  obtain ⟨ht, hn⟩ := integral D r hi
  refine ⟨(D.affine_iff_integral r).mpr ⟨ht, trace_regular_other D r hr⟩,
    (D.affine_iff_integral r).mpr ⟨hn, D.other_regular.mp ?_⟩⟩
  have h := D.other_regular.mpr hr
  rwa [D.o'.mem_ring_iff, D.o'.valuation_le_one_iff, other_norm_ord D r,
    ← D.o'.valuation_le_one_iff, ← D.o'.mem_ring_iff]

theorem trace_principal_part {z : K} (hz : z ∈ D.o.affineRing) :
    pp (D.e (trace D z)) = pp (dilate p (D.e z)) := by
  have h := ((D.affine_iff_integral r).mp hz).2
  ext i
  rw [pp_apply, pp_apply, trace_coeff D r, h _ (by omega), mul_zero, add_zero]

theorem trace_pp {z : K} (hz : z ∈ D.o.affineRing) (i : ℕ) :
    pp (D.e (trace D z)) i =
      if p ∣ i + 1 then pp (D.e z) ((i + 1) / p - 1) else 0 := by
  rw [trace_principal_part D r hz]
  split_ifs with hd
  · obtain ⟨k, hk⟩ := hd
    cases k with
    | zero => simp at hk
    | succ k =>
      have hi : i = upIndex p k := Nat.succ.inj (hk.trans (upIndex_succ p k).symm)
      rw [hi, pp_dilate_upIndex, upIndex_succ, Nat.mul_div_cancel_left _ (NeZero.pos p),
        Nat.add_sub_cancel]
  · exact coeff_dilate_zero (by simpa only [dvd_neg, Int.natCast_dvd_natCast] using hd)

theorem transpose {L : Type*} [Field L] [CharZero L] {z : K} (hz : z ∈ D.o.affineRing)
    (a : ℕ → L) : pair (D.e (trace D z)) a = pair (D.e z) (up p a) := by
  rw [← pair_dilate p, pair_eq_linearCombination, pair_eq_linearCombination,
    trace_principal_part D r hz]

theorem trace_mem_V {z : K} {s : ℕ} (hz : z ∈ D.V s) : trace D z ∈ D.V (p * s) := by
  obtain ⟨ha, hs⟩ := D.mem_V.mp hz
  have ho := ((D.affine_iff_integral r).mp ha).2
  have hd : PoleLE (dilate p (D.e z)) (p * s) := by
    apply poleLE_iff.mpr
    rw [Nat.cast_mul, ← mul_neg]
    exact (LaurentSeries.le_orderTop_substXPow_iff (e := p)).mpr (poleLE_iff.mp hs)
  refine D.mem_V.mpr ⟨(affine D r ha).1, fun n hn => ?_⟩
  rw [trace_coeff D r, hd _ hn, ho _ (by omega), mul_zero, add_zero]

end CuspBad

end
end CuspBad
