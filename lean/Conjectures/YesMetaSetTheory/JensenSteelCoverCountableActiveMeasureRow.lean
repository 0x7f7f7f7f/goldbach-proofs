import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableCompatibleRootMaps.CoverCountableRootMaps
import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableActiveMeasureRow.CoverCountableMeasureRows

theorem Conjectures.YesMetaSetTheory.JensenSteelCoverCountableActiveMeasureRow :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let graph := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let compose := YesMetaZFC.SetTheory.InnerModel.Cp0_d (M := M)
  let embedding := YesMetaZFC.SetTheory.Internal.Spred_emb_d I
  let rankLevel := YesMetaZFC.SetTheory.V_d I
  let space := YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d (M := M)
  let rootValue := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Jcr_value_d (M := M)
  let evaluate := YesMetaZFC.SetTheory.LargeCardinal.Ec_eval_d (M := M)
  let value (K n m q D h s x : M.Domain) : Prop :=
    ∃ r, M.mem r D ∧ compose m n K q s r ∧ entry r x h
  let pointTest (K n m₀ m₁ m₂ q₀ q₁ q₂ D₀ D₁ D₂ h₀ h₁ h₂ A B C U s : M.Domain) : Prop :=
    ∃ a, M.mem a A ∧ ∃ F, M.mem F B ∧ ∃ x, M.mem x C ∧ ∃ W, M.mem W U ∧
      value K n m₀ q₀ D₀ h₀ s a ∧ value K n m₁ q₁ D₁ h₁ s F ∧
      value K n m₂ q₂ D₂ h₂ s x ∧ entry a W F ∧ M.mem x W
  (∀ {ω N V V₀ δ P P' π L K K' m₀ m₁ m₂ a₀ a₁ a₂ D₀ D₀' D₁ D₁' D₂ D₂'
      h₀ h₀' h₁ h₁' h₂ h₂' A A' B B' C C' U U' : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : embedding ω N P V P' π) (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d N)
    (rank : rankLevel δ V₀) (limit : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (ωL : M.MemberSubset ω L) (low : M.MemberSubset L V₀) (upper : M.MemberSubset L K')
    (fixedω : entry ω ω π) (fixed : ∀ i, M.mem i ω → entry i i π)
    (imageK : entry K K' π)
    (spaces : ∀ n, M.mem n ω → ∃ D, M.mem D N ∧ space K n D)
    (hm₀ : M.mem m₀ ω) (hm₁ : M.mem m₁ ω) (hm₂ : M.mem m₂ ω)
    (ha₀ : graph m₀ L a₀) (ha₁ : graph m₁ L a₁) (ha₂ : graph m₂ L a₂)
    (imageD₀ : entry D₀ D₀' π) (imageD₁ : entry D₁ D₁' π) (imageD₂ : entry D₂ D₂' π)
    (imageH₀ : entry h₀ h₀' π) (imageH₁ : entry h₁ h₁' π) (imageH₂ : entry h₂ h₂' π)
    (imageA : entry A A' π) (imageB : entry B B' π)
    (imageC : entry C C' π) (imageU : entry U U' π),
    ∃ n c q₀ q₁ q₂ D T T', M.mem n ω ∧ M.IsSetInjectionFromTo I c n L ∧
      graph m₀ n q₀ ∧ compose m₀ n L q₀ c a₀ ∧
      graph m₁ n q₁ ∧ compose m₁ n L q₁ c a₁ ∧
      graph m₂ n q₂ ∧ compose m₂ n L q₂ c a₂ ∧
      space K n D ∧ entry T T' π ∧ M.mem c T' ∧
      ∀ s, M.mem s T ↔ M.mem s D ∧
        (pointTest K n m₀ m₁ m₂ q₀ q₁ q₂ D₀ D₁ D₂ h₀ h₁ h₂ A B C U s ↔
          pointTest K' n m₀ m₁ m₂ q₀ q₁ q₂ D₀' D₁' D₂' h₀' h₁' h₂' A' B' C' U' c)) ∧
  (∀ {ω K L f g S U E₀ E₁ X₀ X₁ j₀ j₁ H A B G v c T D
      n m₀ m₁ m₂ q₀ q₁ q₂ D₀ D₁ D₂ h₀ h₁ h₂ a₀ a₁ a₂
      R₀ R₁ R₂ W i₀ i₁ i₂ x₀ x₁ x₂ a F x : M.Domain} {upperTruth : Prop}
    (ff : M.IsSetInjectionFromTo I f ω L) (fg : graph ω K g)
    (fA : graph ω S A) (fG : graph ω U G)
    (index₀ : graph X₀ ω E₀) (index₁ : graph X₁ ω E₁)
    (read₀ : ∀ x y, entry x y j₀ ↔ M.mem x X₀ ∧ rootValue ω K L f g E₀ A B G x y)
    (read₁ : ∀ x y, entry x y j₁ ↔ M.mem x X₁ ∧ rootValue ω K L f g E₁ A B G x y)
    (agree : ∀ x, M.mem x H → ∀ y, entry x y j₀ ↔ entry x y j₁)
    (realizes : ∀ i c T, entry i c A → entry i T B →
      ∃ s, M.mem s T ∧ evaluate ω K L f g c s)
    (vc : entry v c A) (vT : entry v T B) (hc : graph n L c)
    (test : ∀ s, M.mem s T ↔ M.mem s D ∧
      (pointTest K n m₀ m₁ m₂ q₀ q₁ q₂ D₀ D₁ D₂ h₀ h₁ h₂ R₀ R₁ R₂ W s ↔ upperTruth))
    (f₀ : graph D₀ R₀ h₀) (f₁ : graph D₁ R₁ h₁) (f₂ : graph D₂ R₂ h₂)
    (hq₀ : graph m₀ n q₀) (hq₁ : graph m₁ n q₁) (hq₂ : graph m₂ n q₂)
    (p₀ : compose m₀ n L q₀ c a₀) (p₁ : compose m₁ n L q₁ c a₁) (p₂ : compose m₂ n L q₂ c a₂)
    (row₀ : entry x₀ i₀ E₀) (row₁ : entry x₁ i₁ E₀) (row₂ : entry x₂ i₂ E₁)
    (sup₀ : entry i₀ a₀ A) (sup₁ : entry i₁ a₁ A) (sup₂ : entry i₂ a₂ A)
    (rep₀ : entry i₀ h₀ G) (rep₁ : entry i₁ h₁ G) (rep₂ : entry i₂ h₂ G)
    (value₀ : entry x₀ a j₀) (value₁ : entry x₁ F j₀) (value₂ : entry x₂ x j₁)
    (common : M.mem x₂ H) (family : graph R₀ W F),
    ∃ V, entry x₂ x j₀ ∧ entry a V F ∧ (M.mem x V ↔ upperTruth)) := by
  intro M Z
  dsimp only
  constructor
  · intro ω N V V₀ δ P P' π L K K' m₀ m₁ m₂ a₀ a₁ a₂ D₀ D₀' D₁ D₁' D₂ D₂'
      h₀ h₀' h₁ h₁' h₂ h₂' A A' B B' C C' U U'
    intro hw tN tV emb rud rank limit power ωL low upper fixedω fixed imageK spaces
      hm₀ hm₁ hm₂ ha₀ ha₁ ha₂ imageD₀ imageD₁ imageD₂ imageH₀ imageH₁ imageH₂
      imageA imageB imageC imageU
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_countable_first_measure_row_l Z
      hw tN tV emb rud rank limit power ωL low upper fixedω fixed imageK spaces
      hm₀ hm₁ hm₂ ha₀ ha₁ ha₂ imageD₀ imageD₁ imageD₂ imageH₀ imageH₁ imageH₂
      imageA imageB imageC imageU
  · intro ω K L f g S U E₀ E₁ X₀ X₁ j₀ j₁ H A B G v c T D
      n m₀ m₁ m₂ q₀ q₁ q₂ D₀ D₁ D₂ h₀ h₁ h₂ a₀ a₁ a₂ R₀ R₁ R₂ W i₀ i₁ i₂ x₀ x₁ x₂ a F x upperTruth
    intro ff fg fA fG index₀ index₁ read₀ read₁ agree realizes vc vT hc test
      f₀ f₁ f₂ hq₀ hq₁ hq₂ p₀ p₁ p₂ row₀ row₁ row₂ sup₀ sup₁ sup₂
      rep₀ rep₁ rep₂ value₀ value₁ value₂ common family
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_countable_measure_on_roots_l Z
      ff fg fA fG index₀ index₁ read₀ read₁ agree realizes vc vT hc test
      f₀ f₁ f₂ hq₀ hq₁ hq₂ p₀ p₁ p₂ row₀ row₁ row₂ sup₀ sup₁ sup₂
      rep₀ rep₁ rep₂ value₀ value₁ value₂ common family
