import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace JumpMax

variable {p : ℕ} [Fact p.Prime]

private theorem card_span (x : ℤ_[p]) (hx : x ≠ 0) :
    Nat.card (ℤ_[p] ⧸ Ideal.span {x}) = p ^ x.valuation := by
  have ha : Associated ((p : ℤ_[p]) ^ x.valuation) x :=
    ⟨PadicInt.unitCoeff hx, by rw [mul_comm, ← PadicInt.unitCoeff_spec hx]⟩
  rw [← Ideal.span_singleton_eq_span_singleton.mpr ha, ← PadicInt.ker_toZModPow]
  exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective
    (ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) x.valuation))).toEquiv).trans
      (Nat.card_zmod _)

private theorem val_prod {ι : Type} (a : ι → ℤ_[p]) (ha : ∀ i, a i ≠ 0)
    (s : Finset ι) : (∏ i ∈ s, a i).valuation = ∑ i ∈ s, (a i).valuation := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, PadicInt.valuation_mul (ha i)
      (prod_ne_zero_iff.mpr fun j _ => ha j), ih]

open Module Submodule

-- Adapted from Mathlib's Submodule.natAbs_det_equiv by Anne Baanen,
-- Alex J. Best and Xavier Roblot, using p-adic cyclic factors.
theorem smith (p r : ℕ) [Fact p.Prime] (D : Matrix (Fin r) (Fin r) ℤ_[p])
    (hD : D.det ≠ 0) :
    Nat.card ((Fin r → ℤ_[p]) ⧸ LinearMap.range D.mulVecLin) = p ^ D.det.valuation := by
  let N := LinearMap.range D.mulVecLin
  let b := Pi.basisFun ℤ_[p] (Fin r)
  let e : (Fin r → ℤ_[p]) ≃ₗ[ℤ_[p]] N :=
    LinearEquiv.ofInjective D.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hD)
  have h : Module.finrank ℤ_[p] N = Module.finrank ℤ_[p] (Fin r → ℤ_[p]) :=
    e.symm.finrank_eq
  let a := smithNormalFormCoeffs b h
  let b' := smithNormalFormTopBasis b h
  let ab := smithNormalFormBotBasis b h
  let e' := b'.equiv ab (Equiv.refl _)
  let f := N.subtype.comp e'.toLinearMap
  have ha : ∀ i, a i ≠ 0 := smithNormalFormCoeffs_ne_zero b h
  have hf : ∀ i, f (b' i) = a i • b' i := by
    intro i
    change N.subtype (b'.equiv ab (Equiv.refl _) (b' i)) = _
    rw [b'.equiv_apply, Equiv.refl_apply]
    exact smithNormalFormBotBasis_def b h i
  have hm : LinearMap.toMatrix b' b' f = Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply, hf, map_smul, Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    by_cases hij : i = j
    · rw [hij, Matrix.diagonal_apply_eq, Finsupp.single_eq_same]
    · rw [Matrix.diagonal_apply_ne _ hij, Finsupp.single_eq_of_ne hij]
  have hd : Associated D.det (∏ i, a i) := by
    have h1 : LinearMap.det (N.subtype.comp e.toLinearMap) = D.det := by
      change LinearMap.det D.mulVecLin = _
      rw [← Matrix.toLin'_apply', LinearMap.det_toLin']
    have h2 : LinearMap.det f = ∏ i, a i := by
      rw [← LinearMap.det_toMatrix b', hm, Matrix.det_diagonal]
    rw [← h1, ← h2]
    exact LinearMap.associated_det_comp_equiv N.subtype e e'
  rw [Nat.card_congr (N.quotientEquivPiSpan b h).toEquiv, Nat.card_pi,
    ← card_span D.det hD, Ideal.span_singleton_eq_span_singleton.mpr hd,
    card_span _ (prod_ne_zero_iff.mpr fun i _ => ha i), val_prod a ha, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i _ => card_span (a i) (ha i)

end JumpMax
