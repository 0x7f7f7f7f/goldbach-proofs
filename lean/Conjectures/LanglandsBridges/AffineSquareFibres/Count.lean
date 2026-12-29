import Mathlib

namespace SqAff
open MvPolynomial

theorem count {k : Type*} [Field k] [CharP k 2] [IsAlgClosed k] {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (b : Fin n → k) :
      let X : Fin n → MvPolynomial (Fin n) k := MvPolynomial.X
      let f := fun i : Fin n =>
        X i ^ 2 - (MvPolynomial.C (b i) + ∑ j : Fin n, MvPolynomial.C (A i j) * X j)
      let I := Ideal.span (Set.range f)
      let S := {x : Fin n → k | ∀ i : Fin n, x i ^ 2 = b i + ∑ j : Fin n, A i j * x j}
      FiniteDimensional k (MvPolynomial (Fin n) k ⧸ I) → IsReduced (MvPolynomial (Fin n) k ⧸ I) →
      S.Finite ∧ S.ncard = Module.finrank k (MvPolynomial (Fin n) k ⧸ I) := by
  classical
  intro X f I S hfin hred
  have hS : S = zeroLocus k I := by
    ext x
    simp [I, zeroLocus_span, f, X, S, sub_eq_zero]
  let ev : S → (MvPolynomial (Fin n) k ⧸ I →ₐ[k] k) := fun x =>
    Ideal.Quotient.liftₐ I (aeval x.val) (mem_zeroLocus_iff.mp (hS ▸ x.property))
  have he (x : S) (p : MvPolynomial (Fin n) k) :
      ev x (Ideal.Quotient.mk I p) = aeval x.val p := rfl
  have hinj : Function.Injective ev := by
    intro x y h
    apply Subtype.ext
    funext i
    have H := congrArg (fun g : MvPolynomial (Fin n) k ⧸ I →ₐ[k] k =>
      g (Ideal.Quotient.mk I (X i))) h
    change ev x _ = ev y _ at H
    rw [he, he] at H
    simpa [X] using H
  let : Finite S := Finite.of_injective ev hinj
  let : Fintype S := Fintype.ofFinite S
  refine ⟨Set.toFinite _, le_antisymm ?_ ?_⟩
  · exact (Nat.card_le_card_of_injective ev hinj).trans
      (card_algHom_le_finrank k (MvPolynomial (Fin n) k ⧸ I) k)
  · let E : (MvPolynomial (Fin n) k ⧸ I) →ₗ[k] (S → k) :=
      LinearMap.pi fun x => (ev x).toLinearMap
    have hE : Function.Injective E := by
      apply (injective_iff_map_eq_zero E).mpr
      intro z hz
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hv : vanishingIdeal k S = I := by
        rw [hS, vanishingIdeal_zeroLocus_eq_radical]
        exact Ideal.radical_eq_iff.mpr ((Ideal.isRadical_iff_quotient_reduced I).mpr hred)
      rw [← hv]
      apply mem_vanishingIdeal_iff.mpr
      intro x hx
      exact (he ⟨x, hx⟩ p).symm.trans (congrFun hz ⟨x, hx⟩)
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Module.finrank_pi k]
    exact LinearMap.finrank_le_finrank_of_injective hE

end SqAff
