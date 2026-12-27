import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementReverseFactor.CoverReplacementReverse
import Conjectures.YesMetaSetTheory.JensenSteelCoveringGeneratedReplacementChain.CoverReplacementGeneratedRows
import Conjectures.YesMetaSetTheory.JensenSteelCoveringGeneratedReplacementChain.CoverReplacementGeneratedTable
import Conjectures.YesMetaSetTheory.JensenSteelCoveringGeneratedReplacementChain.CoverReplacementGeneratedClosed

theorem Conjectures.YesMetaSetTheory.JensenSteelCoveringGeneratedReplacementChain :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let triple := YesMetaZFC.SetTheory.InnerModel.Rd_triple_d (M := M)
  let memModel := YesMetaZFC.SetTheory.Internal.Smem_d I
  let elementary := YesMetaZFC.SetTheory.Internal.Smap_d I
  let extSource := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let payload := YesMetaZFC.SetTheory.LargeCardinal.It_payload_d (M := M)
  let runOf := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_replacement_run_d Z
  let finiteSpace := YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d (M := M)
  let family := YesMetaZFC.SetTheory.LargeCardinal.Em_source_d (M := M)
  let coherent := YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I
  let atoms := YesMetaZFC.SetTheory.LargeCardinal.Ea_atoms_d (M := M)
  let normal := YesMetaZFC.SetTheory.LargeCardinal.En_source_d (M := M)
  let extLocal := YesMetaZFC.SetTheory.LargeCardinal.It_local_d I
  let agreement := YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d (M := M)
  let sourcePower := YesMetaZFC.SetTheory.FilterZF.Source_d (M := M)
  let ownerTheory := YesMetaZFC.SetTheory.Internal.Sc_theory_d I
  let boundedClosure := YesMetaZFC.SetTheory.Internal.Sc_bounded_omega_closed_d I
  let factor := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_replacement_factor_d Z
  let comp := YesMetaZFC.SetTheory.LargeCardinal.It_comp_d (M := M)
  let node (ω p c X R d Y S χ : M.Domain) : Prop :=
    triple p c d χ ∧ memModel c X R ∧ memModel d Y S ∧ elementary ω c d X Y χ ∧
    (∃ A, extSource ω ω A X R) ∧ (∃ B, extSource ω ω B Y S)
  let localData (ω κ κ' L L' F F' X R Y S χ U' T' r : M.Domain) : Prop :=
    (∃ K K', extSource ω κ K X R ∧ extSource ω κ' K' Y S) ∧
    (∃ D, (∀ x y, M.mem x D → (entry x y χ ↔ entry x y r)) ∧ M.mem κ D ∧
      (∀ s A B, M.mem s ω → finiteSpace κ s A → M.mem B X → M.MemberSubset B A → M.mem B D)) ∧
    M.TransitiveSet κ ∧ M.TransitiveSet L ∧ family ω κ L X F ∧ family ω κ' L' Y F' ∧
    coherent ω κ L X F ∧ coherent ω κ' L' Y F' ∧ atoms ω κ L F ∧ atoms ω κ' L' F' ∧
    normal ω κ L X F ∧ normal ω κ' L' Y F' ∧ extLocal ω U' T' κ' L' F' ∧ agreement ω κ' Y U' ∧
    ∃ K V, extSource ω κ' K U' T' ∧ M.mem V U' ∧ sourcePower U' K V
  let nodes (ω n N : M.Domain) : Prop :=
    M.IsSetFunction I N ∧ ∀ i, M.mem i n → ∃ p c X R d Y S χ,
      entry i p N ∧ triple p c d χ ∧ memModel c X R ∧ memModel d Y S ∧ elementary ω c d X Y χ
  let edges (ω G C E C' E' N J J' r : M.Domain) : Prop :=
    M.IsSetFunction I J ∧ M.IsSetFunction I J' ∧ ∀ i l b a p q c X R d Y S χ o P Rₚ o' P' Rₚ' k,
      M.SuccessorOf l i → entry i b G → entry l a G →
      entry l p N → triple p c d χ → memModel c X R → memModel d Y S →
      entry i q N → triple q o o' k → memModel o P Rₚ → memModel o' P' Rₚ' →
      ∃ u v κ κ' L L' F F' j j' h,
        entry b u E ∧ payload u κ L F ∧ entry a κ C ∧
        entry b v E' ∧ payload v κ' L' F' ∧ entry a κ' C' ∧
        entry i j J ∧ entry i j' J' ∧ factor ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h
  let leg (ω c₀ d₀ X₀ Y₀ χ₀ N i s : M.Domain) : Prop :=
    ∃ p c d χ X R Y S f g h, entry i p N ∧ triple p c d χ ∧
      memModel c X R ∧ memModel d Y S ∧ triple s f g h ∧
      elementary ω c₀ c X₀ X f ∧ elementary ω d₀ d Y₀ Y g ∧
      elementary ω c₀ d X₀ Y h ∧ comp f χ h ∧ comp χ₀ g h
  let link (J J' i s t : M.Domain) : Prop :=
    ∃ f g h f' g' h', triple s f g h ∧ triple t f' g' h' ∧
      ∀ j j', entry i j J → entry i j' J' → comp f' j f ∧ comp g' j' g
  let suffix (ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base i A : M.Domain) : Prop :=
    M.IsSetFunction I A ∧
    (∀ t, (∃ s, entry t s A) ↔ M.mem t n ∧ ¬ M.mem t i) ∧
    entry m base A ∧ (∀ t s, entry t s A → leg ω c₀ d₀ X₀ Y₀ χ₀ N t s) ∧
    (∀ t u s v, M.SuccessorOf u t → entry t s A → entry u v A → link J J' t s v)
  ∀ {ω α B H β m n G C E C' E' Original r U T U' T' u u' : M.Domain}
    (run : runOf ω α B H β m n G) (hw : M.IsOmega ω)
    (pairs : ∀ i l b a, M.SuccessorOf l i → entry i b G → entry l a G →
      M.mem a b ∧ ∃ p κ L F p' κ' L' F', entry b p E ∧ payload p κ L F ∧
        entry a κ C ∧ entry b p' E' ∧ payload p' κ' L' F' ∧
        entry a κ' C' ∧ entry κ κ' r ∧ entry L L' r ∧ entry F F' r)
    (lowerMoves : M.IsSetFunction I E) (upperMoves : M.IsSetFunction I E')
    (owner : M.TransitiveSet U) (mu : memModel u U T) (mu' : memModel u' U' T')
    (reflects : elementary ω u u' U U' r) (theory : ownerTheory ω U T) (ωU : M.mem ω U)
    (closed : boundedClosure ω U' T')
    (terminal : ∀ a, entry m a G → M.mem a B → ∃ p c X R d Y S χ,
      entry a p Original ∧ node ω p c X R d Y S χ)
    (inputs : ∀ i l b a p c X R d Y S χ t₀ t₁ κ κ' L L' F F',
      M.SuccessorOf l i → entry i b G → entry l a G →
      node ω p c X R d Y S χ →
      entry b t₀ E → payload t₀ κ L F → entry a κ C →
      entry b t₁ E' → payload t₁ κ' L' F' → entry a κ' C' →
      localData ω κ κ' L L' F F' X R Y S χ U' T' r),
    ∃ N J J', nodes ω n N ∧ edges ω G C E C' E' N J J' r ∧
      ∃ a p c₀ d₀ X₀ Y₀ χ₀ base f₀ g₀ A z s,
        entry m a G ∧ M.mem a B ∧ entry a p Original ∧ entry m p N ∧
        triple p c₀ d₀ χ₀ ∧ triple base f₀ g₀ χ₀ ∧
        (∀ x y, entry x y f₀ ↔ M.mem x X₀ ∧ x = y) ∧
        (∀ x y, entry x y g₀ ↔ M.mem x Y₀ ∧ x = y) ∧
        (∀ x, ¬ M.mem x z) ∧ entry z β G ∧ entry z s A ∧
        M.IsSequenceOfLength I A n ∧ suffix ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base z A := by
  intro M ZC
  dsimp only
  intro ω α B H β m n G C E C' E' Original r U T U' T' u u'
  intro run hw pairs lowerMoves upperMoves owner mu mu' reflects theory ωU closed terminal inputs
  have sourceTerminal : ∀ a, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d m a G → M.mem a B →
      ∃ p c X R d Y S χ, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a p Original ∧
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_replacement_generated_node_d
          (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC) ω p c X R d Y S χ := by
    intro a ma aB
    obtain ⟨p, c, X, R, d, Y, S, χ, row, tag, mx, my, map, src, dst⟩ := terminal a ma aB
    exact ⟨p, c, X, R, d, Y, S, χ, row, tag, mx, my, map, src, dst⟩
  have sourceInputs i l b a p c X R d Y S χ t₀ t₁ κ κ' L L' F F'
      (next : M.SuccessorOf l i)
      (ib : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i b G)
      (la : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d l a G)
      (node : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_replacement_generated_node_d
        (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC) ω p c X R d Y S χ)
      (lo : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b t₀ E)
      (loPayload : YesMetaZFC.SetTheory.LargeCardinal.It_payload_d t₀ κ L F)
      (loCrit : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a κ C)
      (hi : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b t₁ E')
      (hiPayload : YesMetaZFC.SetTheory.LargeCardinal.It_payload_d t₁ κ' L' F')
      (hiCrit : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a κ' C') :
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_replacement_closed_inputs_d
        ZC ω κ κ' L L' F F' X R Y S χ U' T' r := by
    obtain ⟨tag, mx, my, map, src, dst⟩ := node
    obtain ⟨sources, tests, trans, support, lowerFamily, upperFamily, lowerCoherent, upperCoherent,
      lowerAtoms, upperAtoms, lowerNormal, upperNormal, localExt, agree, upperOwner⟩ :=
      inputs i l b a p c X R d Y S χ t₀ t₁ κ κ' L L' F F' next ib la
        ⟨tag, mx, my, map, src, dst⟩ lo loPayload loCrit hi hiPayload hiCrit
    exact ⟨sources, tests, trans, support, lowerFamily, upperFamily, lowerCoherent, upperCoherent,
      lowerAtoms, upperAtoms, lowerNormal, upperNormal, localExt, agree, upperOwner⟩
  obtain ⟨N, J, J', nodes, edges, tail⟩ := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_replacement_run_d.closed_assemble_generated_l ZC
    run hw pairs lowerMoves upperMoves owner mu mu' reflects theory ωU closed sourceTerminal sourceInputs
  exact ⟨N, J, J', ⟨nodes.function, nodes.rows⟩,
    ⟨edges.lower_function, edges.upper_function, edges.actual⟩, tail⟩
