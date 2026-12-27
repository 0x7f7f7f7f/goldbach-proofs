import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementDecomposition.CoverReplacementPairs
import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementChainAssembly.CoverReplacementSuffix
import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementChainAssembly.CoverReplacementAssembly
import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementChainAssembly.CoverReplacementClosed

theorem Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementChainAssembly :
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let triple := YesMetaZFC.SetTheory.InnerModel.Rd_triple_d (M := M)
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let elementary := YesMetaZFC.SetTheory.Internal.Smap_d I
  let comp := YesMetaZFC.SetTheory.LargeCardinal.It_comp_d (M := M)
  let payload := YesMetaZFC.SetTheory.LargeCardinal.It_payload_d (M := M)
  let ultra := YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I
  let source := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let runOf := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_replacement_run_d Z
  let factor (ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h : M.Domain) : Prop :=
    membership o P Rₚ ∧ membership o' P' Rₚ' ∧
    ultra ω κ L F c o j ∧ ultra ω κ' L' F' d o' j' ∧
    elementary ω c o X P j ∧ elementary ω d o' Y P' j' ∧
    elementary ω o o' P P' k ∧ elementary ω c o' X P' h ∧
    comp j k h ∧ comp χ j' h ∧ M.MemberSubset L P ∧ M.MemberSubset L' P' ∧
    (∀ a a', M.mem a L → (entry a a' k ↔ entry a a' r)) ∧
    (∃ K, source ω ω K P Rₚ) ∧ (∃ K, source ω ω K P' Rₚ')
  let leg (ω c₀ d₀ X₀ Y₀ χ₀ N i s : M.Domain) : Prop :=
    ∃ p c d χ X R Y S f g h, entry i p N ∧ triple p c d χ ∧
      membership c X R ∧ membership d Y S ∧ triple s f g h ∧
      elementary ω c₀ c X₀ X f ∧ elementary ω d₀ d Y₀ Y g ∧
      elementary ω c₀ d X₀ Y h ∧ comp f χ h ∧ comp χ₀ g h
  let link (J J' i s t : M.Domain) : Prop :=
    ∃ f g h f' g' h', triple s f g h ∧ triple t f' g' h' ∧
      ∀ j j', entry i j J → entry i j' J' → comp f' j f ∧ comp g' j' g
  let suffix (ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base i A : M.Domain) : Prop :=
    M.IsSetFunction I A ∧
    (∀ t, (∃ s, entry t s A) ↔ M.mem t n ∧ ¬ M.mem t i) ∧
    entry m base A ∧
    (∀ t s, entry t s A → leg ω c₀ d₀ X₀ Y₀ χ₀ N t s) ∧
    (∀ t u s v, M.SuccessorOf u t → entry t s A → entry u v A → link J J' t s v)
  ∀ {ω α B T β m n G C E C' E' Original N J J' r : M.Domain}
    (run : runOf ω α B T β m n G) (hw : M.IsOmega ω)
    (nodeFunction : M.IsSetFunction I N)
    (nodeRows : ∀ i, M.mem i n → ∃ p c X R d Y S χ, entry i p N ∧ triple p c d χ ∧
      membership c X R ∧ membership d Y S ∧ elementary ω c d X Y χ)
    (lowerFunction : M.IsSetFunction I J) (upperFunction : M.IsSetFunction I J')
    (edgeRows : ∀ i l b a p q c X R d Y S χ o P Rₚ o' P' Rₚ' k,
      M.SuccessorOf l i → entry i b G → entry l a G →
      entry l p N → triple p c d χ → membership c X R → membership d Y S →
      entry i q N → triple q o o' k → membership o P Rₚ → membership o' P' Rₚ' →
      ∃ u v κ κ' L L' F F' j j' h,
        entry b u E ∧ payload u κ L F ∧ entry a κ C ∧
        entry b v E' ∧ payload v κ' L' F' ∧ entry a κ' C' ∧
        entry i j J ∧ entry i j' J' ∧
        factor ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h)
    (terminal : ∀ a, entry m a G → M.mem a B →
      ∃ p c X R d Y S χ, entry a p Original ∧ entry m p N ∧ triple p c d χ ∧
        membership c X R ∧ membership d Y S ∧ elementary ω c d X Y χ),
    ∃ a p c₀ d₀ X₀ Y₀ χ₀ base f₀ g₀ A z s,
      entry m a G ∧ M.mem a B ∧ entry a p Original ∧ entry m p N ∧ triple p c₀ d₀ χ₀ ∧
      triple base f₀ g₀ χ₀ ∧
      (∀ x y, entry x y f₀ ↔ M.mem x X₀ ∧ x = y) ∧
      (∀ x y, entry x y g₀ ↔ M.mem x Y₀ ∧ x = y) ∧
      (∀ x, ¬ M.mem x z) ∧ entry z β G ∧ entry z s A ∧ M.IsSequenceOfLength I A n ∧
      suffix ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base z A) ∧
(∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let elementary := YesMetaZFC.SetTheory.Internal.Smap_d I
  let comp := YesMetaZFC.SetTheory.LargeCardinal.It_comp_d (M := M)
  let payload := YesMetaZFC.SetTheory.LargeCardinal.It_payload_d (M := M)
  let ultra := YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I
  let source := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let runOf := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_replacement_run_d Z
  let factor (ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h : M.Domain) : Prop :=
    membership o P Rₚ ∧ membership o' P' Rₚ' ∧
    ultra ω κ L F c o j ∧ ultra ω κ' L' F' d o' j' ∧
    elementary ω c o X P j ∧ elementary ω d o' Y P' j' ∧
    elementary ω o o' P P' k ∧ elementary ω c o' X P' h ∧
    comp j k h ∧ comp χ j' h ∧ M.MemberSubset L P ∧ M.MemberSubset L' P' ∧
    (∀ a a', M.mem a L → (entry a a' k ↔ entry a a' r)) ∧
    (∃ K, source ω ω K P Rₚ) ∧ (∃ K, source ω ω K P' Rₚ')
  ∀ {ω α B H β m n G C E C' E' i l b a p₀ p₁
      κ κ' L L' F F' K K' K₁ X R Y S c d χ U T U' T' u u' r D V : M.Domain}
    (run : runOf ω α B H β m n G)
    (pairs : ∀ s t b a, M.SuccessorOf t s → entry s b G → entry t a G →
      M.mem a b ∧ ∃ p γ J A p' γ' J' A',
        entry b p E ∧ payload p γ J A ∧ entry a γ C ∧
        entry b p' E' ∧ payload p' γ' J' A' ∧ entry a γ' C' ∧
        entry γ γ' r ∧ entry J J' r ∧ entry A A' r)
    (successor : M.SuccessorOf l i) (current : entry i b G) (next : entry l a G)
    (lowerMoves : M.IsSetFunction I E) (upperMoves : M.IsSetFunction I E')
    (owner : M.TransitiveSet U) (owner' : source ω κ' K₁ U' T')
    (mu : membership u U T) (mu' : membership u' U' T') (reflects : elementary ω u u' U U' r)
    (theory : YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω U T) (ωU : M.mem ω U)
    (lowerRow : entry b p₀ E) (lowerPayload : payload p₀ κ L F)
    (upperRow : entry b p₁ E') (upperPayload : payload p₁ κ' L' F')
    (lowerSource : source ω κ K X R) (upperSource : source ω κ' K' Y S)
    (mx : membership c X R) (my : membership d Y S) (base : elementary ω c d X Y χ)
    (sectionAgreement : ∀ x y, M.mem x D → (entry x y χ ↔ entry x y r))
    (critSection : M.mem κ D)
    (tests : ∀ s A B, M.mem s ω → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ s A →
      M.mem B X → M.MemberSubset B A → M.mem B D)
    (κt : M.TransitiveSet κ) (Lt : M.TransitiveSet L)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F)
    (family' : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ' L' Y F')
    (coherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω κ L X F)
    (coherent' : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω κ' L' Y F')
    (atoms : YesMetaZFC.SetTheory.LargeCardinal.Ea_atoms_d ω κ L F)
    (atoms' : YesMetaZFC.SetTheory.LargeCardinal.Ea_atoms_d ω κ' L' F')
    (normal : YesMetaZFC.SetTheory.LargeCardinal.En_source_d ω κ L X F)
    (normal' : YesMetaZFC.SetTheory.LargeCardinal.En_source_d ω κ' L' Y F')
    (loc : YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω U' T' κ' L' F')
    (closed : YesMetaZFC.SetTheory.Internal.Sc_bounded_omega_closed_d I ω U' T')
    (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ' Y U')
    (hV : M.mem V U') (powers : YesMetaZFC.SetTheory.FilterZF.Source_d U' K₁ V),
    M.mem a b ∧ entry a κ C ∧ entry a κ' C' ∧
    ∃ P P' Rₚ Rₚ' o o' j j' k h,
      factor ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h) := by
  constructor
  · intro M Z
    dsimp only
    intro ω α B T β m n G C E C' E' Original N J J' r
    intro run hw nodeFunction nodeRows lowerFunction upperFunction edgeRows terminal
    have edges : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_replacement_edges_d Z ω G C E C' E' N J J' r := by
      refine ⟨lowerFunction, upperFunction, ?_⟩
      intro i l b a p q c X R d Y S χ o P Rₚ o' P' Rₚ' k il ib la lp pTag mc md iq qTag mo mo'
      obtain ⟨u, v, κ, κ', L, L', F, F', j, j', h, bu, uPayload, aκ,
        bv, vPayload, aκ', ij, ij', loCode, hiCode, loUltra, hiUltra,
        loMap, hiMap, shift, composite, loSquare, hiSquare, loSupport, hiSupport,
        support, loSource, hiSource⟩ :=
        edgeRows i l b a p q c X R d Y S χ o P Rₚ o' P' Rₚ' k il ib la lp pTag mc md iq qTag mo mo'
      exact ⟨u, v, κ, κ', L, L', F, F', j, j', h, bu, uPayload, aκ,
        bv, vPayload, aκ', ij, ij', ⟨loCode, hiCode, loUltra, hiUltra,
        loMap, hiMap, shift, composite, loSquare, hiSquare, loSupport, hiSupport,
        support, loSource, hiSource⟩⟩
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_replacement_run_d.assemble_l Z
      run hw ⟨nodeFunction, nodeRows⟩ edges terminal
  · intro M ZC
    dsimp only
    intro ω α B H β m n G C E C' E' i l b a p₀ p₁ κ κ' L L' F F' K K' K₁ X R Y S c d χ U T U' T' u u' r D V
    intro run pairs successor current next lowerMoves upperMoves owner owner' mu mu' reflects theory ωU
    intro lowerRow lowerPayload upperRow upperPayload lowerSource upperSource mx my base sectionAgreement critSection tests
    intro κt Lt family family' coherent coherent' atoms atoms' normal normal' loc closed agree hV powers
    obtain ⟨ab, card, card', P, P', Rₚ, Rₚ', o, o', j, j', k, h, step⟩ :=
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_replacement_run_d.closed_reverse_step_l ZC
        run pairs successor current next lowerMoves upperMoves owner owner' mu mu' reflects theory ωU
        lowerRow lowerPayload upperRow upperPayload lowerSource upperSource mx my base sectionAgreement critSection tests
        κt Lt family family' coherent coherent' atoms atoms' normal normal' loc closed agree hV powers
    exact ⟨ab, card, card', P, P', Rₚ, Rₚ', o, o', j, j', k, h,
      step.lower_code, step.upper_code, step.lower, step.upper, step.lower_map, step.upper_map,
      step.shift, step.composite, step.lower_square, step.upper_square, step.lower_support,
      step.upper_support, step.support, step.lower_source, step.upper_source⟩
