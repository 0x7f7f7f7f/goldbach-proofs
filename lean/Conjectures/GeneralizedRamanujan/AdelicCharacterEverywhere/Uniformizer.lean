import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Pole
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.AlgebraicCurves.Places.Basic
open IntermediateField AlgebraicCurve
namespace ResearchSupport.Defs.Ramanujan
noncomputable section

variable {k F : Type} [Field k] [Finite k] [Field F] [Algebra k F]

def asCurvePlace (k : Type) [Field k] [Finite k] [Algebra k F]
    (v : ValuationSubring F) [IsDiscreteValuationRing v] : AlgebraicCurve.Place k F :=
  ⟨v, finiteConstants v (algebraMap k F), properDVR v, inferInstance⟩

theorem coordinateFromLocalParameter [Algebra (RatFunc k) F] [FunctionField k F]
    [IsScalarTower k (RatFunc k) F] (v : AlgebraicCurve.Place k F) :
    ∃ t : F, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F ∧ Algebra.IsSeparable k⟮t⟯ F := by
  obtain ⟨z,hz⟩ := v.exists_ord_eq_one
  let t := z⁻¹
  have ht : v.ord t = -1 := by rw [show t = z⁻¹ from rfl, v.ord_inv, hz]
  have htr : Transcendental k t := by
    apply poleTranscendental v.toValuationSubring
    intro hm
    have := v.ord_nonneg_of_mem hm
    omega
  have hfd := FunctionField.finiteDimensional_of_adjoin_transcendental htr
  let p := ringChar k
  have hp : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have hf : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hd := AlgebraicCurve.finrank_frobeniusSubfield_eq_of_transcendental p t htr
  refine ⟨t, htr, hfd, Algebra.IsSeparable.of_finrank_fieldRange_frobenius_eq p hd
    (⟨t, mem_adjoin_simple_self k t⟩ : k⟮t⟯) ?_⟩
  change t ∉ (frobenius F p).fieldRange
  rintro ⟨y,hy⟩
  change y ^ p = t at hy
  rw [← hy, AlgebraicCurve.Place.ord, map_pow, WithZero.log_pow, nsmul_eq_mul] at ht
  have hdiv : (p : ℤ) ∣ 1 := ⟨_, by exact (neg_inj.mp ht).symm⟩
  have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdiv
  have := hp.out.one_lt
  omega
end
end ResearchSupport.Defs.Ramanujan
