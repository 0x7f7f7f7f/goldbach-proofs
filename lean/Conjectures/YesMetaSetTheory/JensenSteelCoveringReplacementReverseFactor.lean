import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementDecomposition.CoverReplacementPairs
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CopySuccessor
import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementReverseFactor.CoverReplacementFactor
import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementReverseFactor.CoverReplacementReverse

theorem Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementReverseFactor :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let payload := YesMetaZFC.SetTheory.LargeCardinal.It_payload_d (M := M)
  let membershipCode := YesMetaZFC.SetTheory.Internal.Smem_d I
  let elementaryMap := YesMetaZFC.SetTheory.Internal.Smap_d I
  let composition := YesMetaZFC.SetTheory.LargeCardinal.It_comp_d (M := M)
  let replacementFactor
      (ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h : M.Domain) : Prop :=
    membershipCode o P Rₚ ∧ membershipCode o' P' Rₚ' ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ L F c o j ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ' L' F' d o' j' ∧
      elementaryMap ω c o X P j ∧ elementaryMap ω d o' Y P' j' ∧
      elementaryMap ω o o' P P' k ∧ elementaryMap ω c o' X P' h ∧
      composition j k h ∧ composition χ j' h ∧
      M.MemberSubset L P ∧ M.MemberSubset L' P' ∧
      (∀ a a', M.mem a L → (entry a a' k ↔ entry a a' r)) ∧
      (∃ K, YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ω K P Rₚ) ∧
      (∃ K, YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ω K P' Rₚ')
  (∀ {ω α B H β m n G C E C' E' i l b a p₀ p₁
      κ κ' L L' F F' K K' X R Y S c d χ U T U' T' u u' r D : M.Domain}
    (run : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_replacement_run_d Z ω α B H β m n G)
    (pairs : ∀ s t b a, M.SuccessorOf t s → entry s b G → entry t a G →
      M.mem a b ∧ ∃ p γ J A p' γ' J' A',
        entry b p E ∧ payload p γ J A ∧ entry a γ C ∧
        entry b p' E' ∧ payload p' γ' J' A' ∧ entry a γ' C' ∧
        entry γ γ' r ∧ entry J J' r ∧ entry A A' r)
    (successor : M.SuccessorOf l i) (current : entry i b G) (next : entry l a G)
    (lowerMoves : M.IsSetFunction I E) (upperMoves : M.IsSetFunction I E')
    (owner : M.TransitiveSet U) (owner' : M.TransitiveSet U')
    (mu : membershipCode u U T) (mu' : membershipCode u' U' T')
    (reflects : elementaryMap ω u u' U U' r)
    (theory : YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω U T) (ωU : M.mem ω U)
    (lowerRow : entry b p₀ E) (lowerPayload : payload p₀ κ L F)
    (upperRow : entry b p₁ E') (upperPayload : payload p₁ κ' L' F')
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R)
    (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ' K' Y S)
    (mx : membershipCode c X R) (my : membershipCode d Y S)
    (base : elementaryMap ω c d X Y χ)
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
    (normal' : YesMetaZFC.SetTheory.LargeCardinal.En_source_d ω κ' L' Y F'),
    M.mem a α ∧ M.mem a b ∧ entry a κ C ∧ entry a κ' C' ∧
    ∃ J O A D₀ s T₀ V q e Q W,
      YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ' L' Y S F' J O A D₀ s T₀ V ∧
      YesMetaZFC.SetTheory.Internal.Di_limit_d D₀ s T₀ V q Q W ∧
      YesMetaZFC.SetTheory.Internal.Smdl_d I e Q W ∧
      (YesMetaZFC.SetTheory.Wf_rel_d Q W → ∃ P P' Rₚ Rₚ' o o' j j' k h,
        replacementFactor ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h)) ∧
  (∀ {ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h
       c₀ d₀ X₀ Y₀ χ₀ f g old : M.Domain}
    (step : replacementFactor ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h)
    (lower : elementaryMap ω c₀ c X₀ X f) (upper : elementaryMap ω d₀ d Y₀ Y g)
    (root : elementaryMap ω c₀ d₀ X₀ Y₀ χ₀)
    (lowerPath : composition f χ old) (upperPath : composition χ₀ g old),
    ∃ f' g' new, elementaryMap ω c₀ o X₀ P f' ∧ elementaryMap ω d₀ o' Y₀ P' g' ∧
      elementaryMap ω c₀ o' X₀ P' new ∧ composition f j f' ∧ composition g j' g' ∧
      composition f' k new ∧ composition χ₀ g' new) := by
  intro M Z
  dsimp only
  constructor
  · intro ω α B H β m n G C E C' E' i l b a p₀ p₁
    intro κ κ' L L' F F' K K' X R Y S c d χ U T U' T' u u' r D
    intro run pairs successor current next lowerMoves upperMoves owner owner' mu mu' reflects
    intro theory ωU lowerRow lowerPayload upperRow upperPayload source target mx my base
    intro sectionAgreement critSection tests κt Lt family family' coherent coherent' atoms atoms' normal normal'
    obtain ⟨aα, ab, aκ, aκ', J, O, A, D₀, s, T₀, V, q, e, Q, W, system, limit, model, collapse⟩ :=
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_replacement_run_d.reverse_step_l Z
        run pairs successor current next lowerMoves upperMoves owner owner' mu mu' reflects
        theory ωU lowerRow lowerPayload upperRow upperPayload source target mx my base
        sectionAgreement critSection tests κt Lt family family' coherent coherent' atoms atoms' normal normal'
    refine ⟨aα, ab, aκ, aκ', J, O, A, D₀, s, T₀, V, q, e, Q, W, system, limit, model, ?_⟩
    intro wf
    obtain ⟨P, P', Rₚ, Rₚ', o, o', j, j', k, h, step⟩ := collapse wf
    exact ⟨P, P', Rₚ, Rₚ', o, o', j, j', k, h,
      step.lower_code, step.upper_code, step.lower, step.upper, step.lower_map, step.upper_map,
      step.shift, step.composite, step.lower_square, step.upper_square,
      step.lower_support, step.upper_support, step.support, step.lower_source, step.upper_source⟩
  · intro ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h
    intro c₀ d₀ X₀ Y₀ χ₀ f g old step lower upper root lowerPath upperPath
    obtain ⟨lowerCode, upperCode, lowerUltra, upperUltra, lowerMap, upperMap, shift, composite,
      lowerSquare, upperSquare, lowerSupport, upperSupport, support, lowerSource, upperSource⟩ := step
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_replacement_factor_d.append_l Z
      ⟨lowerCode, upperCode, lowerUltra, upperUltra, lowerMap, upperMap, shift, composite,
        lowerSquare, upperSquare, lowerSupport, upperSupport, support, lowerSource, upperSource⟩
      lower upper root lowerPath upperPath
