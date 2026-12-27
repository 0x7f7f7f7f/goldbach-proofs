import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedClosure
import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableCoordinatePullback.CoverCountableCoordinates

theorem Conjectures.YesMetaSetTheory.JensenSteelCoverCountableCoordinatePullback :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let graph := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let evaluate := YesMetaZFC.SetTheory.LargeCardinal.Ec_eval_d (M := M)
  ∀ {ω N V P P' π D D' L S C A B : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N P V P' π)
    (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d N)
    (closed : YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ω N)
    (fixedω : entry ω ω π) (fixed : ∀ i, M.mem i ω → entry i i π)
    (imageD : entry D D' π) (ωL : M.MemberSubset ω L) (upper : M.MemberSubset L D')
    (capture : ∀ f, graph ω L f → M.mem f V)
    (supports : YesMetaZFC.SetTheory.Fseq_space_d I ω L S)
    (aF : graph ω S A) (bF : graph ω C B)
    (hits : ∀ i a T, entry i a A → entry i T B → ∃ T', entry T T' π ∧ M.mem a T'),
    ∃ f g, M.IsSetInjectionFromTo I f ω L ∧ M.mem g N ∧ graph ω D g ∧
      (∀ i a j x, entry i a A → entry j x a → ∃ n, entry n x f) ∧
      (∀ i j x y s t, entry i x f → entry j y f →
        entry i s g → entry j t g → M.mem x y → M.mem s t) ∧
      ∀ i a T, entry i a A → entry i T B → ∃ r, M.mem r T ∧ evaluate ω D L f g a r := by
  intro M Z
  dsimp only
  intro ω N V P P' π D D' L S C A B
  intro hw tN tV emb rud closed fixedω fixed imageD ωL upper capture supports aF bF hits
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_countable_coordinates_l Z
    hw tN tV emb rud closed fixedω fixed imageD ωL upper capture supports aF bF hits
