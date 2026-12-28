import Mathlib
import Conjectures.GeneralizedRamanujan.NeutralHeckeEmbedding.HeckeEmbedding
import Conjectures.GeneralizedRamanujan.PureInnerClassFiniteness.ClosedOrbits

theorem Conjectures.GeneralizedRamanujan.PureInnerClassFiniteness : (by
  classical
  exact ∀ (F k : Type) [Field F] [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F] (n : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n), Nonempty (ResearchSupport.Defs.Ramanujan.C3.PureInnerIndex G.group)) := by
  intro F k _ _ _ _ _ n G
  let i := (algebraMap F (AlgebraicClosure F)).comp
    ((algebraMap (RatFunc k) F).comp (algebraMap k (RatFunc k)))
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have : CharP (AlgebraicClosure F) (ringChar k) :=
    charP_of_injective_ringHom i.injective _
  have : Infinite (RatFunc k) := Infinite.of_injective _ (RatFunc.algebraMap_injective k)
  have : Infinite F := Infinite.of_injective _ (algebraMap (RatFunc k) F).injective
  exact InnerTransport.Pure.Reduction.of_model k G
    (PI.CQ.Seal.has_representation (ringChar k) G.group G.reductive)
