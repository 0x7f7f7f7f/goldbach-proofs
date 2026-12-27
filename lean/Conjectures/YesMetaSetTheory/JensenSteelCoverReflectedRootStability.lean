import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import Conjectures.YesMetaSetTheory.JensenSteelCoverReflectedCofinality.CoverReflectedCofinality
import Conjectures.YesMetaSetTheory.JensenSteelCoverReflectedRootStability.PhalanxCoverAppendExchange
import Conjectures.YesMetaSetTheory.JensenSteelCoverReflectedRootStability.PhalanxCoverAppendStability

theorem Conjectures.YesMetaSetTheory.JensenSteelCoverReflectedRootStability :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let layer := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let cut := YesMetaZFC.SetTheory.InnerModel.Ra_cut_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  let payload := YesMetaZFC.SetTheory.LargeCardinal.It_payload_d (M := M)
  let memberCode := YesMetaZFC.SetTheory.Internal.Smem_d I
  let cf := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d (M := M)
  let tree := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let maps := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z
  let alc := YesMetaZFC.SetTheory.Internal.Sc_algebra_d (M := M)
  let measurable := fun (X : M.Domain) (tr : M.TransitiveSet X) (alg : alc X)
      (eta : M.Domain) (he : M.mem eta X) =>
    YesMetaZFC.SetTheory.LargeCardinal.Measurable_d
      (YesMetaZFC.SetTheory.Internal.rt_pair_l tr ⟨⟨eta, he⟩⟩ Z.1 alg.pair) ⟨eta, he⟩
  let appended := fun (t s Q E L L' Ebar Wbar κ : M.Domain) =>
    M.IsSequenceOfLength I L' s ∧
    (∀ i nu, entry i nu L' ↔ entry i nu L ∨ i = t ∧ nu = κ) ∧ M.IsOrdinal κ ∧
    (∀ i nu, entry i nu L' → (nu = κ ∨ M.mem nu κ) ∧ M.mem nu Wbar ∧
      ∀ ζ f, M.mem ζ nu → M.mem f Wbar → ¬ M.IsSetBijectionFromTo I f ζ nu) ∧
    (∀ i nu, entry i nu L →
      ∃ c p κ₀ ℓ F X R A b C H, entry i c Q ∧ entry i p E ∧
        payload p κ₀ ℓ F ∧ pair c X R ∧ M.MemberSubset C X ∧
        layer A b C ∧ layer Ebar b C ∧ height nu C ∧ cut A C H ∧ cut Ebar C H)
  (∀ {ω K a s t T Q G E Applied Degree N L D d P S A Ebar Wbar R μ τ V κ : M.Domain}
      (original : tree a s T Q G E Applied Degree N L D)
      (root : ∀ i, ¬ M.mem i a) (tip : M.SuccessorOf s t)
      (terminalRow : entry t d Q) (terminalCode : pair d P S)
      (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ω K Wbar R)
      (oμ : M.IsOrdinal μ) (model : layer Ebar μ Wbar)
      (acceptable : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d (YesMetaZFC.SetTheory.ZF.modelsKP Z) Ebar μ)
      (τμ : M.mem τ μ) (tipLayer : layer A τ V) (tipSub : M.MemberSubset V P)
      (ht : height κ V) (κWbar : M.mem κ Wbar) (oκ : M.IsOrdinal κ)
      (trace : ∀ x, M.mem x V → (M.mem x A ↔ M.mem x Ebar))
      (κCard : ∀ ζ f, M.mem ζ κ → M.mem f Wbar → ¬ M.IsSetBijectionFromTo I f ζ κ)
      (normalSection : ∀ {i c p ν}, entry t d Q → pair d P S →
        entry i c Q → entry i p E → entry i ν L →
        ∃ κ₀ ℓ F X R B b C, payload p κ₀ ℓ F ∧ pair c X R ∧ M.MemberSubset C X ∧
          M.IsOrdinal b ∧ layer B b C ∧ layer A b C ∧ height ν C ∧
          (∀ x, M.mem x C → (M.mem x B ↔ M.mem x A)) ∧
          M.IsLimitOrdinal ν ∧ (ν = κ ∨ M.mem ν κ) ∧
          ∀ ζ f, M.mem ζ ν → M.mem f P → ¬ M.IsSetBijectionFromTo I f ζ ν),
    ∃ L', appended t s Q E L L' Ebar Wbar κ) ∧
  (∀ {ω c d X R Y S j η η' γ γ' : M.Domain}
      (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
      (mx : memberCode c X R) (my : memberCode d Y S)
      (map : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y j)
      (ηη' : entry η η' j) (γγ' : entry γ γ' j) (initial : cf X η γ),
    cf Y η' γ') ∧
  (∀ {ω a s t T Q G E L D L' Ebar Wbar κ W R P S c d i j γ Γ η₀ η δ νcut ν
        N V A B π H critPoint critImage κ' : M.Domain}
      (originalMaps : maps ω a T Q G D) (app : appended t s Q E L L' Ebar Wbar κ)
      (exchange : entry i νcut L') (cRow : entry a c Q) (dRow : entry i d Q)
      (tw : M.TransitiveSet W) (tp : M.TransitiveSet P)
      (cw : memberCode c W R) (cp : memberCode d P S)
      (leg : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G a i j)
      (γImage : entry γ Γ j) (initial : cf W η₀ γ) (target : cf P η Γ)
      (next : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z P η δ)
      (bound : δ = νcut ∨ M.mem δ νcut) (initialCf : M.IsCofinality I ν η₀)
      (continuous : ∀ y, M.mem y η → ∃ x z, M.mem x η₀ ∧ entry x z j ∧ M.mem y z)
      (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
      (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N A V B π)
      (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I N π critPoint critImage)
      (hull : M.IsRangeOf I H π) (contains : ∀ x, (x = ν ∨ M.mem x ν) → M.mem x H)
      (closed : YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ν H)
      (tbar : M.TransitiveSet Wbar) (abar : alc Wbar) (aw : alc W)
      (weaselImage : entry Wbar W π) (cutImage : entry κ κ' π)
      (stable : ∀ μ (μW : M.mem μ W), M.mem μ κ' → M.IsCofinality I ν μ →
        ¬ measurable W tw aw μ μW),
    ∃ ηWbar : M.mem η Wbar, ¬ measurable Wbar tbar abar η ηWbar) := by
  intro M Z
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro wOmega K a s t T Q G E Applied Degree N L D d P S A Ebar Wbar R mu tau V kappa
    intro tree root tip terminalRow terminalCode source oMu model acceptable tauMu tipLayer tipSub
    intro height kappaWbar oKappa trace kappaCard normalSection
    obtain ⟨L', data⟩ := YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_append_exchange_l Z
      tree root tip terminalRow terminalCode source oMu model acceptable tauMu tipLayer tipSub
      height kappaWbar oKappa trace kappaCard normalSection
    exact ⟨L', data.graph, data.rows, data.ordinal, data.cardinals, data.sections⟩
  · exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_internal_cofinality_image_l Z
  · intro wOmega a s t T Q G E L D L' Ebar Wbar kappa W R P S c d i j gamma Gamma eta0 eta delta nuCut nu
    intro N V A B pi H critPoint critImage kappa'
    intro maps app exchange cRow dRow tw tp cw cp leg gammaImage initial target next bound initialCf
    intro continuous tn tv emb crit hull contains closed tbar abar aw weaselImage cutImage stable
    have data : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_appended_exchanges_d
        Z t s Q E L L' Ebar Wbar kappa := ⟨app.1, app.2.1, app.2.2.1, app.2.2.2.1, app.2.2.2.2⟩
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_appended_measurable_excluded_l Z
      maps data exchange cRow dRow tw tp cw cp leg gammaImage initial target next bound initialCf
      continuous tn tv emb crit hull contains closed tbar abar aw weaselImage cutImage stable
