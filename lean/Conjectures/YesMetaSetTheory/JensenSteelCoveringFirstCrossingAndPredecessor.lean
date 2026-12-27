import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxTablesPrefix
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeBound
import Conjectures.YesMetaSetTheory.JensenSteelCoveringFirstCrossingAndPredecessor.CoveringFirstCrossing
import Conjectures.YesMetaSetTheory.JensenSteelCoveringFirstCrossingAndPredecessor.CoveringPrototypePredecessor

theorem Conjectures.YesMetaSetTheory.JensenSteelCoveringFirstCrossingAndPredecessor :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let payload := YesMetaZFC.SetTheory.LargeCardinal.It_payload_d (M := M)
  let crosses := fun (E N κ i : M.Domain) =>
    ∃ p κ₀ ℓ F ν, entry i p E ∧ payload p κ₀ ℓ F ∧ entry i ν N ∧ M.mem κ ν
  let firstCrossing := fun (E N t κ i : M.Domain) =>
    ((M.mem i t ∧ crosses E N κ i) ∨ i = t) ∧ ∀ j, M.mem j i → ¬ crosses E N κ j
  let nextCardinal := fun (C β lam : M.Domain) =>
    ∃ k, M.SuccessorOf k β ∧ entry k lam C
  ∀ {a s t T Q G E Applied Degree N L D α α' C : M.Domain}
      (tree : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
      (tip : M.SuccessorOf s t) (cards : M.IsSequenceOfLength I C α') (cardLength : M.SuccessorOf α' α),
    ∃ H A B, M.IsSetFunctionFromTo I H α s ∧
      (∀ β i, entry β i H ↔ M.mem β α ∧ ∃ κ, entry β κ C ∧ firstCrossing E N t κ i) ∧
      M.IsSetFunction I A ∧ M.IsDomainOf I α A ∧
      (∀ β lam, entry β lam A ↔ M.mem β α ∧ nextCardinal C β lam) ∧
      M.IsSetFunction I B ∧ M.IsDomainOf I α B ∧
      (∀ β c, entry β c B ↔ ∃ i, entry β i H ∧ entry i c Q) ∧
      (∀ {β i r j p κ κ₀ ℓ F ν : M.Domain}
          (select : entry β i H) (card : entry β κ C) (stage : M.SuccessorOf r j)
          (branch : entry r i T) (move : entry j p E) (active : payload p κ₀ ℓ F)
          (row : entry j ν N) (oκ : M.IsOrdinal κ) (oν : M.IsOrdinal ν),
        ν = κ ∨ M.mem ν κ) ∧
      (∀ {T' E' N' β i j r p κ ℓ F κα : M.Domain}
          (select : entry β i H) (card : entry β κ C) (past : M.mem t j) (oj : M.IsOrdinal j)
          (κκα : M.mem κ κα)
          (prefixRows : ∀ h ν, M.mem h t → (entry h ν N' ↔ entry h ν N ∧
            ∃ q k ℓ₀ F₀, entry h q E ∧ payload q k ℓ₀ F₀))
          (atTip : entry t κα N') (stage : M.SuccessorOf j r)
          (move : entry r p E') (active : payload p κ ℓ F)
          (firstExchange : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_first_exchange_d T' E' N'),
        YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T' i j ∧
          ∃ lam c, entry β lam A ∧ nextCardinal C β lam ∧ entry β c B ∧ entry i c Q) := by
  intro M Z
  dsimp only
  intro a s t T Q G E Applied Degree N L D α α' C tree tip cards cardLength
  obtain ⟨H, A, B, cuts⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d.cover_cut_tables_l Z tree tip cards cardLength
  refine ⟨H, A, B, cuts.crossing_table, cuts.crossing, cuts.next_table, cuts.next_domain,
    cuts.next_cardinal, cuts.model_table, cuts.model_domain, cuts.model, ?_, ?_⟩
  · intro β i r j p κ κ₀ ℓ F ν select card stage branch move active row oκ oν
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_cut_tables_d.branch_support_le_l Z
      cuts tree.order cards.2.1 select card stage branch move active row oκ oν
  · intro T' E' N' β i j r p κ ℓ F κα select card past oj κκα prefixRows atTip stage move active firstExchange
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_cut_tables_d.appended_predecessor_l Z
      cuts cards.2.1 select card past oj κκα prefixRows atTip stage move active firstExchange
