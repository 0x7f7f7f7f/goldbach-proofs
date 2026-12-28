import Conjectures.YesMetaSetTheory.JensenSteelWeaselDefinability
import Conjectures.YesMetaSetTheory.JensenSteelWeaselLocalDefinabilityPrefix.LocalCorePrefixRepresentation

theorem Conjectures.YesMetaSetTheory.JensenSteelWeaselLocalDefinabilityPrefix :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    (ω X T K U : M.Domain),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let LocalPrefix (P : M.Domain) : Prop :=
    ∀ x, M.mem x P ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_weasel_def_at_d I ω X T K U x
  ∃ P, LocalPrefix P ∧ ∀ Q, LocalPrefix Q → Q = P := by
  intro M Z ω X T K U
  obtain ⟨P, spec⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_local_core_prefix_representation_exists_l Z
      (ω := ω) (X := X) (T := T) (K := K) (U := U)
  refine ⟨P, spec.member_iff, ?_⟩
  intro Q other
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_local_core_prefix_unique_l Z ⟨other⟩ spec
