import Conjectures.YesMetaSetTheory.JensenSteelComparisonExcludesOldRoot
import Conjectures.YesMetaSetTheory.JensenSteelOldRootExclusionFromActivity.CoverComparisonOldRootActive

theorem Conjectures.YesMetaSetTheory.JensenSteelOldRootExclusionFromActivity :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l V
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let tree := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let maps := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z
  let step := YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z
  let arrow := YesMetaZFC.SetTheory.LargeCardinal.It_map_d (M := M)
  let payload := YesMetaZFC.SetTheory.LargeCardinal.It_payload_d (M := M)
  let literal := YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I
  let coded := YesMetaZFC.SetTheory.Internal.Smem_d I
  let rows := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I
  let hull := YesMetaZFC.SetTheory.Fc_hull_d I
  let start (a β T G E r t s i p e h : M.Domain) : Prop :=
    M.mem s β ∧ M.mem a s ∧ M.SuccessorOf s i ∧
    YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T r s ∧ entry s t T ∧
    (∀ q, M.mem a q → entry q t T → s = q ∨ M.mem s q) ∧
    entry i p E ∧ arrow G r s e ∧ arrow G s t h
  ∀ {ω a β T Q G E A Degrees N L D r t f a' β' T' Q' G' E' A' Degrees' N' L' D' r' t' g
      c X R d Y S cut Γ C labels keys eval tuples targetKeys targetEval : M.Domain}
    (leftTree : tree a β T Q G E A Degrees N L D)
    (rightTree : tree a' β' T' Q' G' E' A' Degrees' N' L' D')
    (leftMaps : maps ω a T Q G D)
    (rightMaps : maps ω a' T' Q' G' D')
    (leftSteps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → step ω T Q G E i s)
    (rightSteps : ∀ i s, M.mem s β' → M.mem a' s → M.SuccessorOf s i → step ω T' Q' G' E' i s)
    (leftSources : ∀ h v, entry h v Q → YesMetaZFC.SetTheory.LargeCardinal.It_source_d Z ω v)
    (rightSources : ∀ h v, entry h v Q' → YesMetaZFC.SetTheory.LargeCardinal.It_source_d Z ω v)
    (leftLiteral : ∀ h v, entry h v Q → literal v)
    (rightLiteral : ∀ h v, entry h v Q' → literal v)
    (leftRoot : M.mem r a ∨ r = a) (rightRoot : M.mem r' a' ∨ r' = a')
    (leftAfter : M.mem a t) (rightAfter : M.mem a' t')
    (leftRootRow : entry r c Q) (rightRootRow : entry r' c Q')
    (leftTargetRow : entry t d Q) (rightTargetRow : entry t' d Q')
    (rootModel : coded c X R) (targetModel : coded d Y S) (targetTrans : M.TransitiveSet Y)
    (leftTerminal : arrow G r t f) (rightTerminal : arrow G' r' t' g)
    (first : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_first_exchange_d T E N)
    (oldExchange : M.mem r a → ∀ ν, entry r ν N → M.MemberSubset ν cut)
    (sourceGraph : M.IsSetFunctionFromTo I eval keys X)
    (targetGraph : M.IsSetFunctionFromTo I targetEval targetKeys Y)
    (tupleSpace : YesMetaZFC.SetTheory.Fseq_space_d I ω X tuples)
    (tableDomain : M.IsCartesianProduct I keys labels tuples)
    (leftRows : rows ω X Y labels eval targetEval f)
    (rightRows : rows ω X Y labels eval targetEval g)
    (common : ∀ y, M.mem y Γ → (∃ x, entry x y f) ∧ (∃ x, entry x y g))
    (lowerTrans : M.TransitiveSet C)
    (leftFixed : ∀ x, M.mem x C → entry x x f)
    (rightFixed : ∀ x, M.mem x C → entry x x g)
    (compare : ∀ {s i p e h s' i' p' e' h' κ ℓ F ν : M.Domain},
      M.mem r a → start a β T G E r t s i p e h → start a' β' T' G' E' r' t' s' i' p' e' h' →
      payload p κ ℓ F → entry r ν N → M.mem κ ν → M.mem κ cut →
      ∃ ℓ' F', payload p' κ ℓ' F' ∧
        ((ℓ = ℓ' ∧ p ≠ p') ∨ ∃ v U W, entry v U F ∧ entry v W F' ∧ U ≠ W) ∧
        ∀ θ, (θ = ℓ ∨ θ = ℓ') → M.MemberSubset θ ℓ → M.MemberSubset θ ℓ' →
          ∀ x, M.mem x θ → entry x x h ∧ entry x x h')
    (cover : ∀ {s i p e h κ ℓ F}, start a β T G E r t s i p e h → payload p κ ℓ F → M.mem κ cut →
      ∀ n D, M.mem n ω → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D → M.MemberSubset D C ∧
        ∀ A H, (∀ x, M.mem x A ↔ ∃ y, (M.mem y Γ ∨ M.mem y C) ∧ entry x y f) →
          hull ω X labels eval A H → ∃ P collapse, M.TransitiveSet P ∧ YesMetaZFC.SetTheory.Mc_iso_d H P collapse ∧
            ∀ B, M.mem B X → M.MemberSubset B D → M.mem B P),
    r = a := by
  intro M V
  dsimp only
  intro ω a β T Q G E A Degrees N L D r t f a' β' T' Q' G' E' A' Degrees' N' L' D' r' t' g
    c X R d Y S cut Γ C labels keys eval tuples targetKeys targetEval
  intro leftTree rightTree leftMaps rightMaps leftSteps rightSteps leftSources rightSources
    leftLiteral rightLiteral leftRoot rightRoot leftAfter rightAfter leftRootRow rightRootRow
    leftTargetRow rightTargetRow rootModel targetModel targetTrans leftTerminal rightTerminal first
    oldExchange sourceGraph targetGraph tupleSpace tableDomain leftRows rightRows common lowerTrans
    leftFixed rightFixed compare cover
  have startFields {a β T G E r t s i p e h : M.Domain}
      (b : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_branch_start_d a β T G E r t s i p e h) :=
    And.intro b.node (And.intro b.after_roots (And.intro b.successor (And.intro b.predecessor
      (And.intro b.on_branch (And.intro b.least (And.intro b.operation (And.intro b.first_map b.tail_map)))))))
  refine YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_comparison_exclude_old_root_l V
    leftTree rightTree leftMaps rightMaps leftSteps rightSteps leftSources rightSources
    leftLiteral rightLiteral leftRoot rightRoot leftAfter rightAfter leftRootRow rightRootRow
    leftTargetRow rightTargetRow rootModel targetModel targetTrans leftTerminal rightTerminal first
    oldExchange sourceGraph targetGraph tupleSpace tableDomain leftRows rightRows common lowerTrans
    leftFixed rightFixed ?_ (fun l p hc => cover (startFields l) p hc)
  intro hr s i p e h s' i' p' e' h' leftStart rightStart
  have step := leftSteps i s leftStart.node leftStart.after_roots leftStart.successor
  obtain ⟨κ, ℓ, F, ν, payload, row, below, belowCut⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_branch_start_d.old_root_payload_below_l
      (YesMetaZFC.SetTheory.ZFC.models_zf_l V) leftStart leftTree step hr first (oldExchange hr)
  obtain ⟨ℓ', F', payload', differs, fixed⟩ :=
    compare hr (startFields leftStart) (startFields rightStart) payload row below belowCut
  exact ⟨κ, ℓ, ℓ', F, F', payload, payload', differs, fixed⟩
