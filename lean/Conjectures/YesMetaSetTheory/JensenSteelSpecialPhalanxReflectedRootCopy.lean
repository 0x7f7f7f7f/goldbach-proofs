import Conjectures.YesMetaSetTheory.JensenSteelCoveringFirstCrossingAndPredecessor.CoveringFirstCrossing
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorNondrop.PhalanxSuccessorNondrop
import Conjectures.YesMetaSetTheory.JensenSteelCoverReflectedCofinality.DerivedCommonPoint
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxReflectedRootCopy.SpecialPhalanxExchange
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxReflectedRootCopy.SpecialPhalanxRootRows
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxReflectedRootCopy.SpecialPhalanxCopyStep

theorem Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxReflectedRootCopy :
  ∀ {M : YesMetaZFC.SetTheory.Structure},
  let kp_pair_l := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (M := M)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let Js_cover_cut_tables_d := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_cut_tables_d (M := M)
  let Js_phalanx_tables_d := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d (M := M)
  let Js_phalanx_applied_step_d := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_applied_step_d (M := M)
  let It_map_d := YesMetaZFC.SetTheory.LargeCardinal.It_map_d (M := M)
  let Ep_source_d := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d (M := M)
  let exchange := fun (Z : M.Models YesMetaZFC.SetTheory.ZF) (α A r U : M.Domain) =>
    let I := kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    M.IsSetFunction I U ∧ M.IsDomainOf I α U ∧
      ∀ γ L, entry γ L U ↔ M.mem γ α ∧
        ∃ lam, entry γ lam A ∧
          ∀ x, M.mem x L ↔ ∃ y, M.mem y lam ∧ ∃ z, entry y z r ∧ M.mem x z
  (∀ (Z : M.Models YesMetaZFC.SetTheory.ZF),
    let I := kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
    (∀ {α s t C E N Q H A B ω X P Y R r : M.Domain}
        (cuts : Js_cover_cut_tables_d Z α s t C E N Q H A B)
        (reflection : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω X P Y R r)
        (transTarget : M.TransitiveSet Y),
      ∃ U, exchange Z α A r U) ∧
    (∀ {α α' s t C E N Q H A B U ω X P Y R r β κ κ' lam : M.Domain}
        (upper : exchange Z α A r U)
        (cuts : Js_cover_cut_tables_d Z α s t C E N Q H A B)
        (cards : M.IsIncreasingOrdinalSequence I C α')
        (hω : M.IsOmega ω) (transSource : M.TransitiveSet X) (transTarget : M.TransitiveSet Y)
        (reflection : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω X P Y R r)
        (βα : M.mem β α) (card : entry β κ C) (image : entry κ κ' r)
        (lamRow : entry β lam A) (limit : M.IsLimitOrdinal lam) (inSource : M.MemberSubset lam X),
      M.mem κ lam ∧ ∃ L, entry β L U ∧ M.mem κ' L ∧
        ∀ γ L', M.mem γ β → entry γ L' U → M.MemberSubset L' κ') ∧
    (∀ {ω a s i T Q G E A K N L D β c d b X R j p κ ell F degree : M.Domain}
        (tree : Js_phalanx_tables_d Z a s T Q G E A K N L D)
        (hω : M.IsOmega ω) (tip : M.SuccessorOf s i) (root : M.mem β a)
        (owner : entry i c Q) (applied : entry β d Q) (target : YesMetaZFC.SetTheory.Internal.Smdl_d I b X R)
        (payload : YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ ell F)
        (active : YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω c d b j p),
      ∃ v T' Q' G' E' A' K' e,
        YesMetaZFC.SetTheory.LargeCardinal.It_order_d v T' ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_extension_d s i β T Q G E v T' Q' G' E' ∧
        M.IsSequenceOfLength I Q' v ∧ M.IsSetFunction I G' ∧ M.IsSetFunction I E' ∧
        M.IsSetFunction I A' ∧ M.IsSequenceOfLength I K' v ∧
        (∀ x q, entry x q Q' ↔ entry x q Q ∨ x = s ∧ q = b) ∧
        (∀ x y f, It_map_d G' x y f ↔ It_map_d G x y f ∨
          y = s ∧ ((x = s ∧ f = e) ∨ (x = β ∧ f = j))) ∧
        (∀ x q, entry x q E' ↔ entry x q E ∨ x = i ∧ q = p) ∧
        (∀ x q, entry x q A' ↔ entry x q A ∨ x = s ∧ q = d) ∧
        (∀ x k, entry x k K' ↔ entry x k K ∨ x = s ∧ k = degree) ∧
        (∀ x y f, It_map_d G' x y f → entry x y T') ∧
        YesMetaZFC.SetTheory.Internal.Smdl_d I b X R ∧
        YesMetaZFC.SetTheory.Internal.Smap_d I ω b b X X e ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω T' Q' G' E' i s ∧
        Js_phalanx_applied_step_d T' Q' E' A' K' D i s β c d d b p κ ell F degree)) ∧
  (∀ (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
    let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
    let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
    let I := kp_pair_l Kp
    ∀ {α α' s₀ t₀ C E₀ N₀ Q₀ H A B U₀ P₀ V₀ R₀ r
      ω κ κ' lam ell ell' F F' KX KY KN KN' X R Y S N T N' T' P W c c' b b' q π σ j₀ V
      i s β a Tlow Qlow Glow Elow Alow Klow Dlow p degree
      Tup Qup Gup Eup Aup Kup Nup Lup Dup : M.Domain}
      (cuts : Js_cover_cut_tables_d Z α s₀ t₀ C E₀ N₀ Q₀ H A B)
      (cards : M.IsIncreasingOrdinalSequence I C α')
      (tU : M.TransitiveSet U₀) (tV : M.TransitiveSet V₀)
      (reflection : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω U₀ P₀ V₀ R₀ r)
      (βα : M.mem β α) (card : entry β κ C) (reflected : entry κ κ' r)
      (lamRow : entry β lam A) (limit : M.IsLimitOrdinal lam) (inSource : M.MemberSubset lam U₀)
      (old : Js_phalanx_applied_step_d Tlow Qlow Elow Alow Klow Dlow i s β b c c q p κ ell F degree)
      (oldMaps : M.IsSetFunction I Glow) (oldArrow : It_map_d Glow β s j₀)
      (tree : Js_phalanx_tables_d Z a s Tup Qup Gup Eup Aup Kup Nup Lup Dup)
      (βa : M.mem β a) (ownerRow : entry i b' Qup) (appliedRow : entry β c' Qup)
      (source : Ep_source_d I ω κ KX X R) (target : Ep_source_d I ω κ' KY Y S)
      (owner : Ep_source_d I ω κ KN N T) (owner' : Ep_source_d I ω κ' KN' N' T')
      (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ X N)
      (agree' : YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω κ' Y N') (inside : M.MemberSubset N' Y)
      (branches : YesMetaZFC.SetTheory.Internal.Sc_branch_d ω Y)
      (hierarchy : YesMetaZFC.SetTheory.Internal.Sc_hierarchy_d Y)
      (powers : YesMetaZFC.SetTheory.Internal.Sc_power_d Y)
      (cover : YesMetaZFC.SetTheory.Internal.Sc_cover_d Y)
      (small : YesMetaZFC.SetTheory.Internal.Sh_source_d Kp ω Y)
      (ownerBranches : YesMetaZFC.SetTheory.Internal.Sc_branch_d ω N')
      (ownerPowers : YesMetaZFC.SetTheory.Internal.Sc_power_d N')
      (ownerCover : YesMetaZFC.SetTheory.Internal.Sc_cover_d N')
      (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
      (my : YesMetaZFC.SetTheory.Internal.Smem_d I c' Y S)
      (hπ : YesMetaZFC.SetTheory.Internal.Smap_d I ω c c' X Y π)
      (mn : YesMetaZFC.SetTheory.Internal.Smem_d I b N T)
      (mn' : YesMetaZFC.SetTheory.Internal.Smem_d I b' N' T')
      (hσ : YesMetaZFC.SetTheory.Internal.Smap_d I ω b b' N N' σ)
      (rootAgreement : ∀ x y, M.mem x lam → entry x y r → entry x y π)
      (ownerAgreement : ∀ x y, M.mem x lam → entry x y r → entry x y σ)
      (len : entry ell ell' σ) (extender : entry F F' σ)
      (maps : YesMetaZFC.SetTheory.LargeCardinal.Ea_maps_d ω κ X π σ)
      (locality : YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω N T κ ell F)
      (ellLimit : M.IsLimitOrdinal ell)
      (level : YesMetaZFC.SetTheory.LargeCardinal.Er_level_d N ell V)
      (mdl : YesMetaZFC.SetTheory.Internal.Smem_d I q P W)
      (ultra : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ ell F c q j₀),
    ∃ U L P' W' q' j' k p' v Tnew Qnew Gnew Enew Anew Knew,
      exchange Z α A r U ∧ entry β L U ∧ M.mem κ' L ∧
      (∀ γ L', M.mem γ β → entry γ L' U → M.MemberSubset L' κ') ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I q' P' W' ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ' ell' F' c' q' j' ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω q q' P P' k ∧
      (∀ f, It_map_d Glow β s f → ∀ x x' y y',
        entry x x' π → entry x y f → entry x' y' j' → entry y y' k) ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω b' c' q' j' p' ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_order_d v Tnew ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_extension_d s i β Tup Qup Gup Eup v Tnew Qnew Gnew Enew ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω Tnew Qnew Gnew Enew i s ∧ It_map_d Gnew β s j' ∧
      Js_phalanx_applied_step_d Tnew Qnew Enew Anew Knew Dup i s β b' c' c' q' p' κ' ell' F' degree ∧
      (∀ x y, M.mem x ell → entry x y σ → entry x y k) ∧ entry ell ell' k) := by
  intro M
  dsimp only
  constructor
  · intro Z
    refine ⟨?_, ?_, ?_⟩
    · intro α s t C E N Q H A B ω X P Y R r cuts reflection transTarget
      obtain ⟨U, upper⟩ :=
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_cut_tables_d.reflected_exchange_l Z
          cuts reflection transTarget
      exact ⟨U, upper.graph, upper.domain, upper.rows⟩
    · intro α α' s t C E N Q H A B U ω X P Y R r β κ κ' lam
        upper cuts cards hω transSource transTarget reflection βα card image lamRow limit inSource
      have table : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_exchange_table_d Z α A r U :=
        ⟨upper.1, upper.2.1, upper.2.2⟩
      exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_exchange_table_d.first_root_l Z
        table cuts cards hω transSource transTarget reflection βα card image lamRow limit inSource
    · intro ω a s i T Q G E A K N L D β c d b X R j p κ ell F degree
        tree hω tip root owner applied target payload active
      exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d.root_successor_rows_l Z
        (degree := degree) tree hω tip root owner applied target payload active
  · intro ZC
    intro α α' s₀ t₀ C E₀ N₀ Q₀ H A B U₀ P₀ V₀ R₀ r
      ω κ κ' lam ell ell' F F' KX KY KN KN' X R Y S N T N' T' P W c c' b b' q π σ j₀ V
      i s β a Tlow Qlow Glow Elow Alow Klow Dlow p degree
      Tup Qup Gup Eup Aup Kup Nup Lup Dup
      cuts cards tU tV reflection βα card reflected lamRow limit inSource old oldMaps oldArrow
      tree βa ownerRow appliedRow source target owner owner' agree agree' inside
      branches hierarchy powers cover small ownerBranches ownerPowers ownerCover
      mx my hπ mn mn' hσ rootAgreement ownerAgreement len extender maps locality ellLimit level mdl ultra
    obtain ⟨U, L, P', W', q', j', k, p', v, Tnew, Qnew, Gnew, Enew, Anew, Knew, upper, rest⟩ :=
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_copy_root_successor_l ZC
        cuts cards tU tV reflection βα card reflected lamRow limit inSource old oldMaps oldArrow
        tree βa ownerRow appliedRow source target owner owner' agree agree' inside
        branches hierarchy powers cover small ownerBranches ownerPowers ownerCover
        mx my hπ mn mn' hσ rootAgreement ownerAgreement len extender maps locality ellLimit level mdl ultra
    exact ⟨U, L, P', W', q', j', k, p', v, Tnew, Qnew, Gnew, Enew, Anew, Knew,
      ⟨upper.graph, upper.domain, upper.rows⟩, rest⟩
