import Mathlib
import Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity.StandardLevi
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3

/- EDGE IV C3: the integral places give open levels in the restricted product. -/
theorem Conjectures.GeneralizedRamanujan.IntegralLevelOpen :
  (by
  classical
  exact ∀ (F : Type) [Field F] (n : ℕ) (H : ResearchSupport.Defs.Ramanujan.C3.GroupModel F n), ∀ v : ResearchSupport.Defs.Ramanujan.Place F, IsOpen (H.level v : Set (H.localPoints v))) := by
  intro F _ n H v
  have hO : IsOpen (LocalIntegers v : Set (LocalField v)) := Valued.isOpen_valuationSubring _
  have hp : IsOpen {a : MatGroup n (LocalField v) | ∀ i j, a.val i j ∈ LocalIntegers v} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact hO.preimage (show Continuous (fun a : MatGroup n (LocalField v) => a.val i j)
      from (continuous_apply_apply i j).comp (show Continuous (fun x : MatGroup n (LocalField v) => x.val) from Units.continuous_val))
  exact (hp.inter (hp.preimage continuous_inv)).preimage continuous_subtype_val
