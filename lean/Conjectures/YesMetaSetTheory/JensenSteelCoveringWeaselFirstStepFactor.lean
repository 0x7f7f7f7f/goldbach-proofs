import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxTablesPrefix
import Conjectures.YesMetaSetTheory.JensenSteelCoveringWeaselFirstStepFactor.CoveringTerminalWeaselFirstStep

theorem Conjectures.YesMetaSetTheory.JensenSteelCoveringWeaselFirstStepFactor :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l V
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ {ω a β T Q G E A Degrees N L D r t s i p e g κ ℓ F c X R b Y S μ z : M.Domain}
    (start : M.mem s β ∧ M.mem a s ∧ M.SuccessorOf s i ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T r s ∧ entry s t T ∧
      (∀ q, M.mem a q → entry q t T → s = q ∨ M.mem s q) ∧ entry i p E ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_map_d G r s e ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_map_d G s t g)
    (tree : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a β T Q G E A Degrees N L D)
    (step : YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω T Q G E i s)
    (sources : ∀ h v, entry h v Q → YesMetaZFC.SetTheory.LargeCardinal.It_source_d Z ω v)
    (literal : ∀ h v, entry h v Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I v)
    (rootRow : entry r c Q) (rootModel : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (firstRow : entry s b Q) (firstModel : YesMetaZFC.SetTheory.Internal.Smem_d I b Y S)
    (payload : YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ ℓ F)
    (oμ : M.IsOrdinal μ) (μY : M.mem μ Y) (zY : M.mem z Y),
    ∃ n a₀ D₀ f θ B H G₀ b₀ N₀ S₀ j σ v,
      M.mem n ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n ℓ a₀ ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D₀ ∧
      M.mem f X ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d D₀ X f ∧
      M.SuccessorOf θ μ ∧ (∀ x, M.mem x B ↔ M.mem x ℓ ∧ (M.mem x θ ∨ ∃ h, entry h x a₀)) ∧
      YesMetaZFC.SetTheory.Fseq_space_d I ω B H ∧ M.IsRestrictionOf I G₀ F H ∧
      (¬ M.mem μ ℓ → B = ℓ ∧ G₀ = F) ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω κ B G₀ c b₀ j ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I b₀ N₀ S₀ ∧ M.TransitiveSet N₀ ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω b₀ b N₀ Y σ ∧
      (∀ x, M.mem x θ → entry x x σ) ∧ M.mem v N₀ ∧ entry v z σ ∧
      ∀ A₀, M.MemberSubset A₀ μ → (∃ B₀, entry B₀ A₀ σ) → M.mem A₀ N₀ := by
  intro M V
  dsimp only
  intro ω a β T Q G E A Degrees N L D r t s i p e g κ ℓ F c X R b Y S μ z
  intro start tree step sources literal rootRow rootModel firstRow firstModel payload oμ μY zY
  rcases start with ⟨hs, afterRoots, successor, predecessor, onBranch, least, operation, firstMap, tailMap⟩
  have originalStart : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_branch_start_d a β T G E r t s i p e g :=
    ⟨hs, afterRoots, successor, predecessor, onBranch, least, operation, firstMap, tailMap⟩
  change YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_weasel_factor_d
    (YesMetaZFC.SetTheory.ZFC.models_zf_l V) ω κ ℓ X c Y b F μ z
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_branch_start_d.weasel_factor_l V
    originalStart tree step sources literal rootRow rootModel firstRow firstModel payload oμ μY zY
