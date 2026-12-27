import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ActivityRead
import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementDecomposition.CoverReplacementPredecessor
import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementDecomposition.CoverReplacementDecomposition
import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementDecomposition.CoverReplacementUniqueness
import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementDecomposition.CoverReplacementPairs

theorem Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementDecomposition :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let payload := YesMetaZFC.SetTheory.LargeCardinal.It_payload_d (M := M)
  let predecessor (C E b c : M.Domain) : Prop :=
    M.mem c b ∧ ∃ κ p L F, entry c κ C ∧ entry b p E ∧ payload p κ L F
  let predecessorTable (α B C E T : M.Domain) : Prop :=
    M.IsSetFunctionFromTo I T α α ∧
      ∀ b c, entry b c T ↔ M.mem b α ∧
        ((M.mem b B ∧ c = b) ∨ (¬ M.mem b B ∧ predecessor C E b c))
  let firstStopRun (ω α B T β k n G : M.Domain) : Prop :=
    M.mem n ω ∧ M.SuccessorOf n k ∧ M.IsSetFunctionFromTo I G n α ∧
      (∀ z, (∀ x, ¬ M.mem x z) → entry z β G) ∧
      (∃ b, entry k b G ∧ M.mem b B) ∧
      (∀ i b, M.mem i k → entry i b G → ¬ M.mem b B) ∧
      (∀ i j b c, M.SuccessorOf j i → entry i b G → entry j c G → entry b c T)
  ∀ {ω α B C E C' E' r X Y β : M.Domain}
    (hw : M.IsOmega ω) (βa : M.mem β α)
    (lowerCards : M.IsSequenceOfLength I C α)
    (upperCards : M.IsIncreasingOrdinalSequence I C' α)
    (upperMoves : M.IsSetFunction I E')
    (reflection : M.IsSetInjectionFromTo I r X Y)
    (images : ∀ i κ, entry i κ C → ∃ κ', entry i κ' C' ∧ entry κ κ' r)
    (special : ∀ b, M.mem b α → ¬ M.mem b B → ∃ c, predecessor C' E' b c)
    (copies : ∀ b, M.mem b α → ¬ M.mem b B →
      ∃ p κ L F p' κ' L' F', entry b p E ∧ payload p κ L F ∧
        entry b p' E' ∧ payload p' κ' L' F' ∧
        entry κ κ' r ∧ entry L L' r ∧ entry F F' r),
    ∃ T k n G, predecessorTable α B C' E' T ∧
      firstStopRun ω α B T β k n G ∧
      (∀ k' n' G', firstStopRun ω α B T β k' n' G' → k = k' ∧ n = n' ∧ G = G') ∧
      (∀ i j b c, M.mem i j → entry i b G → entry j c G → M.mem c b) ∧
      ∀ i j b c, M.SuccessorOf j i → entry i b G → entry j c G →
        M.mem c b ∧ ∃ p κ L F p' κ' L' F',
          entry b p E ∧ payload p κ L F ∧ entry c κ C ∧
          entry b p' E' ∧ payload p' κ' L' F' ∧ entry c κ' C' ∧
          entry κ κ' r ∧ entry L L' r ∧ entry F F' r := by
  intro M Z
  dsimp only
  intro ω α B C E C' E' r X Y β
  intro hw βa lowerCards upperCards upperMoves reflection images special copies
  obtain ⟨T, k, n, G, table, run, unique, decreasing, readPairs⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_replacement_decompose_pairs_l Z
      hw βa lowerCards upperCards upperMoves reflection images special copies
  refine ⟨T, k, n, G, ⟨table.graph, table.rows⟩, ?_, ?_, decreasing, readPairs⟩
  · exact ⟨run.finite, run.length, run.graph, run.start, run.terminal, run.earlier, run.steps⟩
  · rintro k' n' G' ⟨finite, length, graph, start, terminal, earlier, steps⟩
    exact unique k' n' G' ⟨finite, length, graph, start, terminal, earlier, steps⟩
