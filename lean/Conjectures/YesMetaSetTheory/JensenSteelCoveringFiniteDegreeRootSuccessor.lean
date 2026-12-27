import Conjectures.YesMetaSetTheory.JensenSteelCoveringFiniteApplicationDegree.CoveringProjectumCardinalReturn
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxPostLimitSuccessor.SpecialPhalanxRootRows
import Conjectures.YesMetaSetTheory.JensenSteelCoveringFiniteDegreeRootSuccessor.CoveringFiniteApplicationStep

theorem Conjectures.YesMetaSetTheory.JensenSteelCoveringFiniteDegreeRootSuccessor :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let layer := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let acceptable := YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp
  let degree := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_largest_degree_d (M := M)
  let memModel := YesMetaZFC.SetTheory.Internal.Smem_d I
  let tables := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let treeOrder := YesMetaZFC.SetTheory.LargeCardinal.It_order_d (M := M)
  let treeExtension := YesMetaZFC.SetTheory.LargeCardinal.It_extension_d (M := M)
  let treeStep := YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z
  let appliedStep := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_applied_step_d (M := M)
  ∀ {ω κ c W R lam E μ τ V A a X F ν
      lastRoot s i T Q G E₀ Applied Degrees Nu Lambda D β ownerCode rootCode rootRel
      b Y S j p ell F₀ : M.Domain}
    (tree : tables lastRoot s T Q G E₀ Applied Degrees Nu Lambda D)
    (tip : M.SuccessorOf s i) (root : M.mem β lastRoot)
    (ownerRow : entry i ownerCode Q) (rootRow : entry β rootCode Q)
    (prototype : memModel rootCode X rootRel) (target : YesMetaZFC.SetTheory.Internal.Smdl_d I b Y S)
    (payload : YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ ell F₀)
    (active : YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω ownerCode rootCode b j p)
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ c W R)
    (next : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z W κ lam)
    (oμ : M.IsOrdinal μ) (reflected : layer E μ W) (acc : acceptable E μ)
    (τμ : M.mem τ μ) (reflectedLow : layer E τ V) (prototypeLow : layer A τ V)
    (sharedHeight : height lam V) (indexBound : M.MemberSubset τ a)
    (oa : M.IsOrdinal a) (level : layer A a X) (prototypeAcc : acceptable A a)
    (finite : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_finite_projecta_d Z ω A a X F)
    (lowest : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_omega_projectum_d ω F ν)
    (low : M.mem ν lam)
    (masterClosed : ∀ {m n ρ b₀ d₀ Y₀ u b' Y' P e S'}, M.SuccessorOf n m →
      (∃ x, M.mem x m) → entry n ρ F →
      YesMetaZFC.SetTheory.InnerModel.Ra_r1_d Kp ω A b₀ d₀ Y₀ ρ u b' Y' P e S' →
      YesMetaZFC.SetTheory.InnerModel.Ra_closed_d P Y'),
    ∃ n v T' Q' G' E' Applied' Degrees',
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_finite_application_d Z ω A X F ν κ lam τ V n ∧
      memModel rootCode X rootRel ∧ treeOrder v T' ∧ treeExtension s i β T Q G E₀ v T' Q' G' E' ∧
      M.IsSetFunction I Applied' ∧ M.IsSequenceOfLength I Degrees' v ∧
      (∀ x q, entry x q Applied' ↔ entry x q Applied ∨ x = s ∧ q = rootCode) ∧
      (∀ x k, entry x k Degrees' ↔ entry x k Degrees ∨ x = s ∧ k = n) ∧
      (∀ k, entry s k Degrees' ↔ degree ω F ν κ k) ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' β s j ∧ treeStep ω T' Q' G' E' i s ∧
      appliedStep T' Q' E' Applied' Degrees' D i s β ownerCode rootCode rootCode b p κ ell F₀ n := by
  intro M Z
  dsimp only
  intro ω κ c W R lam E μ τ V A a X F ν
  intro lastRoot s i T Q G E₀ Applied Degrees Nu Lambda D β ownerCode rootCode rootRel b Y S j p ell F₀
  intro tree tip root ownerRow rootRow prototype target payload active source next oμ reflected acc
  intro τμ reflectedLow prototypeLow sharedHeight indexBound oa level prototypeAcc finite lowest low masterClosed
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d.cover_finite_root_successor_l
    Z tree tip root ownerRow rootRow prototype target payload active source next oμ reflected acc
      τμ reflectedLow prototypeLow sharedHeight indexBound oa level prototypeAcc finite lowest low masterClosed
