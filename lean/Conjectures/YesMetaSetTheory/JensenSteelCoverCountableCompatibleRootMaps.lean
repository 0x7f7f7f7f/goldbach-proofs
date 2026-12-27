import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedClosure
import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableCompatibleRootMaps.CoverCountableRootMaps

theorem Conjectures.YesMetaSetTheory.JensenSteelCoverCountableCompatibleRootMaps :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let graph := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let evaluate := YesMetaZFC.SetTheory.LargeCardinal.Ec_eval_d (M := M)
  let value (ω D L f g E A B G x y : M.Domain) : Prop :=
    ∃ i, M.mem i ω ∧ ∃ a T h r,
      entry x i E ∧ entry i a A ∧ entry i T B ∧ entry i h G ∧
      M.mem r T ∧ evaluate ω D L f g a r ∧ entry r y h
  ∀ {ω N V V₀ δ P P' π D D' L S C U A B G E₀ E₁ X₀ X₁ Y₀ Y₁ H : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N P V P' π)
    (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d N)
    (closed : YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ω N)
    (fixedω : entry ω ω π) (fixed : ∀ i, M.mem i ω → entry i i π)
    (imageD : entry D D' π) (ωL : M.MemberSubset ω L) (upper : M.MemberSubset L D')
    (rank : YesMetaZFC.SetTheory.V_d I δ V₀) (limit : M.IsLimitOrdinal δ)
    (power : M.IsPowerSetOf V V₀) (low : M.MemberSubset L V₀)
    (supports : YesMetaZFC.SetTheory.Fseq_space_d I ω L S)
    (aF : graph ω S A) (bF : graph ω C B) (gF : graph ω U G)
    (hits : ∀ i a T, entry i a A → entry i T B → ∃ T', entry T T' π ∧ M.mem a T')
    (index₀ : graph X₀ ω E₀) (index₁ : graph X₁ ω E₁)
    (types₀ : ∀ x i T h, entry x i E₀ → entry i T B → entry i h G →
      ∃ Dom, graph Dom Y₀ h ∧ M.MemberSubset T Dom)
    (types₁ : ∀ x i T h, entry x i E₁ → entry i T B → entry i h G →
      ∃ Dom, graph Dom Y₁ h ∧ M.MemberSubset T Dom)
    (overlap₀ : M.MemberSubset H X₀) (overlap₁ : M.MemberSubset H X₁)
    (sameRows : ∀ x, M.mem x H → ∀ i k a b h e,
      entry x i E₀ → entry x k E₁ → entry i a A → entry k b A →
      entry i h G → entry k e G → a = b ∧ h = e),
    ∃ f g j₀ j₁, M.IsSetInjectionFromTo I f ω L ∧ M.mem g N ∧ graph ω D g ∧
      (∀ i j x y s t, entry i x f → entry j y f →
        entry i s g → entry j t g → M.mem x y → M.mem s t) ∧
      (∀ i a T, entry i a A → entry i T B → ∃ r, M.mem r T ∧ evaluate ω D L f g a r) ∧
      graph X₀ Y₀ j₀ ∧ graph X₁ Y₁ j₁ ∧
      (∀ x y, entry x y j₀ ↔ M.mem x X₀ ∧ value ω D L f g E₀ A B G x y) ∧
      (∀ x y, entry x y j₁ ↔ M.mem x X₁ ∧ value ω D L f g E₁ A B G x y) ∧
      ∀ x, M.mem x H → ∀ y, entry x y j₀ ↔ entry x y j₁ := by
  intro M Z
  dsimp only
  intro ω N V V₀ δ P P' π D D' L S C U A B G E₀ E₁ X₀ X₁ Y₀ Y₁ H
  intro hw tN tV emb rud closed fixedω fixed imageD ωL upper rank limit power low
  intro supports aF bF gF hits index₀ index₁ types₀ types₁ overlap₀ overlap₁ sameRows
  simpa only [YesMetaZFC.SetTheory.InnerModel.NoWoodin.Jcr_value_d] using
    (YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_countable_root_maps_l Z
      hw tN tV emb rud closed fixedω fixed imageD ωL upper rank limit power low
      supports aF bF gF hits index₀ index₁ types₀ types₁ overlap₀ overlap₁ sameRows)
