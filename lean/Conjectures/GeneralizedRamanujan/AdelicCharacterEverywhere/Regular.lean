import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Uniformizer
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.AlgebraicCurves.Cohomology.Adelic.Index
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental
open AlgebraicCurve
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {k F : Type} [Field k] [Finite k] [Field F] [Algebra k F] [IsCurveOver k F]

omit [Finite k] [IsCurveOver k F] in
theorem regularAtAll {x : F} (h : x ∈ LSpace (0 : Divisor k F))
    (v : AlgebraicCurve.Place k F) : x ∈ v.toValuationSubring := by
  by_cases hx : x = 0
  · simp [hx]
  exact v.mem_of_ord_nonneg hx (by simpa using ((mem_lSpace_iff_ord.mp h).resolve_left hx) v)

omit [Finite k] in
theorem noPositiveOrder {x : F} (h : x ∈ LSpace (0 : Divisor k F))
    (v : AlgebraicCurve.Place k F) (hp : 0 < v.ord x) : x = 0 := by
  classical
  by_contra hx
  obtain ⟨D,hD,hd⟩ := HasPrincipalDivisors.exists_divisor (K := k) x hx
  have hn : ∀ w, 0 ≤ (D - Finsupp.single v (1 : ℤ)) w := by
    intro w
    rw [Finsupp.sub_apply, hD]
    by_cases hw : w = v
    · subst w; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hw, sub_zero]
      exact w.ord_nonneg_of_mem (regularAtAll h w)
  have he := Divisor.degree_nonneg_of_nonneg hn
  rw [map_sub, hd, Divisor.degree_single, one_mul] at he
  have _ : Module.Finite k v.ResidueField := IsCurveOver.finite_residueField v
  have hdeg : 0 < v.deg := Module.finrank_pos
  omega

theorem finiteRegular (v : AlgebraicCurve.Place k F) :
    FiniteDimensional k (LSpace (0 : Divisor k F)) := by
  let T := LSpace (0 : Divisor k F)
  let f : T → v.ResidueField := fun x => IsLocalRing.residue _ ⟨x.val, regularAtAll x.property v⟩
  have hf : Function.Injective f := by
    intro x y he
    have hm : (⟨x.val-y.val, regularAtAll (T.sub_mem x.property y.property) v⟩ :
        v.toValuationSubring) ∈ IsLocalRing.maximalIdeal v.toValuationSubring := by
      rw [← IsLocalRing.residue_eq_zero_iff]
      change IsLocalRing.residue _ ((⟨x.val,regularAtAll x.property v⟩ : v.toValuationSubring) -
        ⟨y.val,regularAtAll y.property v⟩) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr he
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact ((v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos _).mp hm).elim id
      (noPositiveOrder (T.sub_mem x.property y.property) v)
  have _ : Module.Finite k v.ResidueField := IsCurveOver.finite_residueField v
  have _ : Finite v.ResidueField := Module.finite_of_finite k
  have _ : Finite T := Finite.of_injective f hf
  exact Module.Finite.of_finite

end
end ResearchSupport.Defs.Ramanujan
