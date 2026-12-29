import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Defs

/- Adapted from the parallel private proof of AdjointQuadraticInvariantAsymptotics,
   by the sibling agent for Theorem 37.4. Rechecked independently for Theorem 36.14. -/

noncomputable section
open scoped Classical
open ACG
namespace ATQ

variable {K : Type} [Field K] {A : Type} [Semiring A] [Algebra K A]

theorem quot_surjective (K : Type) [Field K] : Function.Surjective (quot K) :=
  RingCon.mkₐ_surjective _

theorem letter_sq_zero {v : V8 K} (hv : v ∈ X8 K) :
    letter K v * letter K v = 0 := by
  change quot K (incl K v) * quot K (incl K v) = 0
  rw [← map_mul, ← map_zero (quot K)]
  exact Quotient.sound (RingCon.le_ringConGen _ _ ⟨v, hv, rfl, rfl⟩)

def lift (F : V8 K →ₗ[K] A) (hF : ∀ v ∈ X8 K, F v * F v = 0) : Alg K →ₐ[K] A :=
  RingCon.liftₐ (Rel K) (TensorAlgebra.lift K F) <| by
    apply RingCon.ringConGen_le.mpr
    rintro _ _ ⟨v, hv, rfl, rfl⟩
    change TensorAlgebra.lift K F (incl K v * incl K v) = TensorAlgebra.lift K F 0
    rw [map_mul, map_zero, incl, TensorAlgebra.lift_ι_apply, hF v hv]

theorem lift_quot (F : V8 K →ₗ[K] A) (hF : ∀ v ∈ X8 K, F v * F v = 0) (w : U K) :
    lift F hF (quot K w) = TensorAlgebra.lift K F w := rfl

theorem lift_letter (F : V8 K →ₗ[K] A) (hF : ∀ v ∈ X8 K, F v * F v = 0) (v : V8 K) :
    lift F hF (letter K v) = F v := TensorAlgebra.lift_ι_apply F v

theorem hom_ext {F G : Alg K →ₐ[K] A} (h : ∀ v, F (letter K v) = G (letter K v)) :
    F = G := by
  apply RingCon.Quotient.hom_extₐ
  ext v
  exact h v

end ATQ
