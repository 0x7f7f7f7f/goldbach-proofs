import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureUltrapowerCover
import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureShortComponent
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import Conjectures.YesMetaSetTheory.JensenSteelShortExtenderCoverAndRepresentatives.PhalanxMeasureShortFactorCover
import Conjectures.YesMetaSetTheory.JensenSteelShortExtenderCoverAndRepresentatives.PhalanxMeasureSuccessorRepresentatives

theorem Conjectures.YesMetaSetTheory.JensenSteelShortExtenderCoverAndRepresentatives :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let node := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let fnGraph := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let powerIn := YesMetaZFC.SetTheory.FilterZF.Source_d (M := M)
  let normalMeasure := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_normal_measure_d (M := M)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let shortValue (ω X κ L a f g : M.Domain) : Prop :=
    M.mem g X ∧ ∃ n, M.mem n ω ∧ ∃ D t,
      fnGraph n L a ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D ∧
      (M.mem t X ∧ fnGraph κ D t ∧ ∀ x, M.mem x κ → ∀ s, M.mem s D →
        entry x s t → YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_measure_patch_d κ L n a x s) ∧
      YesMetaZFC.SetTheory.InnerModel.Cp0_d κ D X t f g
  (∀ {ω κ K X R K' Y R' L U P T B C c G p Q W e : M.Domain}
    (source : node ω κ K X R) (target : node ω κ K' Y R')
    (lim : M.IsLimitOrdinal κ) (closed : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d X)
    (measure : normalMeasure X κ U)
    (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (hP : M.mem P X) (power : powerIn X κ P)
    (hT : M.mem T X) (finite : YesMetaZFC.SetTheory.Fseq_space_d I ω κ T)
    (hB : M.mem B X) (powers : powerIn X T B)
    (hC : M.mem C X) (families : powerIn X B C)
    (raw : YesMetaZFC.SetTheory.InnerModel.Dj_raw_d κ X U R c G p Q W) (collapse : YesMetaZFC.SetTheory.Wc_iso_d Q W Y e),
    ∃ F J O E A i H S q D V k,
      M.mem F X ∧ YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ L X R F J O E A i H S ∧ YesMetaZFC.SetTheory.Internal.Di_limit_d A i H S q D V ∧
      M.IsSetBijectionFromTo I k D Q ∧
      (∀ d d' r r', entry d r k → entry d' r' k → (entry d d' V ↔ entry r r' W)) ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ea_subset_d ω κ X Y ∧ ∀ Z₀, M.mem Z₀ X → M.MemberSubset Z₀ κ →
        ∃ a f d g r, YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q a f d ∧ shortValue ω X κ L a f g ∧
          entry g r p ∧ entry d r k ∧ entry r Z₀ e) ∧
  (∀ {ω κ ν A δ β K N R J X S K' Y T L U P c G p Q W e F J₀ O E B j H S₀ q C V : M.Domain}
    (owner : node ω κ K N R) (source : node ω κ J X S)
    (target : node ω κ K' Y T)
    (oδ : M.IsOrdinal δ) (full : level A δ N) (acc : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp A δ)
    (hβ : M.mem β δ) (short : level A β X) (height : YesMetaZFC.SetTheory.InnerModel.Ra_height_d ν X)
    (next : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z N κ ν) (lim : M.IsLimitOrdinal κ)
    (measure : normalMeasure N κ U) (hP : M.mem P N) (power : powerIn N κ P)
    (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (raw : YesMetaZFC.SetTheory.InnerModel.Dj_raw_d κ X U S c G p Q W) (collapse : YesMetaZFC.SetTheory.Wc_iso_d Q W Y e)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F)
    (rows : ∀ n a V₀ D, M.mem n ω → fnGraph n L a → entry a V₀ F → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D →
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_measure_component_d X κ L n a U D V₀)
    (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ L X S F J₀ O E B j H S₀) (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d B j H S₀ q C V),
    ∃ k e', M.IsSetBijectionFromTo I k C Q ∧ YesMetaZFC.SetTheory.Wc_iso_d C V Y e' ∧
      (∀ D α, entry D α e' ↔ ∃ r, entry D r k ∧ entry r α e) ∧
      ∀ α, M.mem α ν →
        ∃ w n a D f u g r, M.mem α Y ∧ M.mem w N ∧ M.mem w Y ∧ M.IsSetInjectionFromTo I w α κ ∧
          M.mem n ω ∧ fnGraph n L a ∧
          (∀ i y, entry i y a → y = κ) ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D ∧ M.mem f X ∧ fnGraph D X f ∧
          YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q a f u ∧ shortValue ω X κ L a f g ∧
          entry g r p ∧ entry u r k ∧ entry r α e ∧ entry u α e') := by
  intro M Z
  dsimp only
  constructor
  · intro ω κ K X R K' Y R' L U P T B C c G p Q W e source target lim closed measure hL succ
      hP power hT finite hB powers hC families raw collapse
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_short_extender_cover_l Z
      source target lim closed measure hL succ hP power hT finite hB powers hC families raw collapse
  · intro ω κ ν A δ β K N R J X S K' Y T L U P c G p Q W e F J₀ O E B j H S₀ q C V
      owner source target oδ full acc hβ short height next lim measure hP power hL succ raw collapse
      family rows system limit
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_short_successor_representatives_l Z
      owner source target oδ full acc hβ short height next lim measure hP power hL succ raw collapse
      family rows system limit
