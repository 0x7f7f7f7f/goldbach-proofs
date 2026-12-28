import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import Conjectures.YesMetaSetTheory.JensenSteelLimitAgreementCofinalLegs.CoverLeastWitnessAtLimit

theorem Conjectures.YesMetaSetTheory.JensenSteelLimitAgreementCofinalLegs :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let Legs := fun ω δ T Q G d Y V W ξ i model X S incoming : M.Domain =>
    Row i model Q ∧ YesMetaZFC.SetTheory.Internal.Smdl_d I model X S ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i δ incoming ∧
    YesMetaZFC.SetTheory.Internal.Smap_d I ω model d X Y incoming ∧ (∀ y, M.mem y ξ → M.mem y X) ∧
    (∀ x, M.mem x ξ → (M.mem x W ↔ M.mem x X)) ∧
    (∀ x, M.mem x ξ → Row x x incoming)
  ∀ {ω α δ T Q G d Y V κ Ξ W : M.Domain}
    (row : Row δ d Q) (target : YesMetaZFC.SetTheory.Internal.Smdl_d I d Y V)
    (diagram : YesMetaZFC.SetTheory.LargeCardinal.It_diagram_d I ω α T Q G) (limitMem : M.mem δ α)
    (cover : YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T Q G δ)
    (cofinal : ∀ x, M.mem x κ → ∃ ξ, M.mem ξ Ξ ∧ M.mem x ξ)
    (legs : ∀ ξ, M.mem ξ Ξ → ∃ i model X S incoming, Legs ω δ T Q G d Y V W ξ i model X S incoming),
∀ x, M.mem x κ → (M.mem x W ↔ M.mem x Y) := by
  intro M Z Kp I Row Legs ω α δ T Q G d Y V κ Ξ W row target diagram limitMem cover cofinal legs
  let system : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_least_witness_limit_system_d Z ω α δ T Q G d Y V κ Ξ W :=
    ⟨row, target, diagram, limitMem, cover, cofinal, fun ξ hξ => by
      obtain ⟨i, m, X, S, f, r, low, edge, map, closed, agree, fixed⟩ := legs ξ hξ
      exact ⟨i, m, X, S, f, r, low, edge, map, closed, agree, fixed⟩⟩
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_least_witness_limit_system_d.direct_limit_agreement_l Z system
