import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxPostLimitSuccessor.SpecialPhalanxCopyPostLimit
import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableSavedActiveRow.CoverCountableTreeActiveMeasure

/-! # §5.22 非极限拥有者上的活动复制后继

原坏树下一行的实际活动证书给出拥有者内的局部扩张子。同一原超幂经
移位复制得到上方超幂，两侧再追加同一后继行和带交换条件的对象复制表。
这里不要求拥有者节点是极限，也不读取已有的上方后继树或完整上方复制图。

详细定理额外返回本次已经构造的函数性、逐行读回律、映射有序性及
拥有者复制箭头；原公开定理保持原签名，只丢弃这些新增字段。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

include ZC in
private theoremₛ js_cover_active_keep_old_limit_l
    {s i β T Q G E v T₁ Q₁ G₁ E₁ δ b : M.Domain}
    (hδ : M.mem δ s) (old : It_limit_d T Q G δ)
    (extension : It_extension_d s i β T Q G E v T₁ Q₁ G₁ E₁)
    (readQ : ∀ h d, Rd_entry_d h d Q₁ ↔ Rd_entry_d h d Q ∨ h = s ∧ d = b) :
    It_limit_d T₁ Q₁ G₁ δ := by
  intro c X R row pair y hy
  have previous := ((readQ δ c).mp row).resolve_right
    (fun h => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) s (h.1 ▸ hδ))
  obtain_dep ⟨k, kδ, onBranch, f, leg, x, xy⟩ := old c X R previous pair y hy
  exact ⟨k, kδ, (extension.2.1 k δ).mpr (Or.inl onBranch), f,
    (extension.2.2.2.1 k δ f hδ).mpr leg, x, xy⟩

/-- 从原前缀的根/拥有者复制箭头和原坏树下一行的实际活动载荷出发，
    生成上下两条活动后继及同一张新增复制表。拥有者节点 `i` 不受极限限制。
    该详细版本同时返回构造完整双前缀所需的实际行证书。 -/
theoremₛ js_cover_special_copy_active_successor_detailed_l
    {ω a s i β T Q G E A K N L D U Q' G' E' A' K' N' L' D' H
      c c' b b' X R Y S O V O' V' KX KY KO KO' π σ κ κ' ell ell' F F'
      P W q j p degree W₀ : M.Domain}
    (lower : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a s T Q G E A K N L D)
    (upper : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a s U Q' G' E' A' K' N' L' D')
    (previous : M.SuccessorOf s i) (root : M.mem β a)
    (copy : Js_cover_copy_rows_d (ZFC.models_zf_l ZC) ω s Q G Q' G' H)
    (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) s H)
    (lowerRootRow : Rd_entry_d β c Q) (upperRootRow : Rd_entry_d β c' Q')
    (lowerOwnerRow : Rd_entry_d i b Q) (upperOwnerRow : Rd_entry_d i b' Q')
    (rootCopy : Rd_entry_d β π H) (ownerCopy : Rd_entry_d i σ H)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ KX X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' KY Y S)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ KO O V) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' KO' O' V')
    (mSource : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (mTarget : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c' Y S)
    (mOwner : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b O V) (mOwner' : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b' O' V')
    (rootCritical : Rd_entry_d κ κ' π) (ownerCritical : Rd_entry_d κ κ' σ)
    (lengthImage : Rd_entry_d ell ell' σ) (extenderImage : Rd_entry_d F F' σ)
    (leftAgree : Ea_agree_d ω κ X O) (rightAgree : Ea_agree_d ω κ' Y O')
    (rightInside : M.MemberSubset O' Y)
    (rightBranches : Sc_branch_d ω Y) (rightHierarchy : Sc_hierarchy_d Y)
    (rightPowers : Sc_power_d Y) (rightCover : Sc_cover_d Y)
    (rightSmall : Sh_source_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω Y)
    (ownerBranches' : Sc_branch_d ω O') (ownerPowers' : Sc_power_d O')
    (ownerCover' : Sc_cover_d O')
    (finiteMaps : Ea_maps_d ω κ X π σ)
    (limitLength : M.IsLimitOrdinal ell) (level : Er_level_d O ell W₀)
    (mdl : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q P W)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ ell F c q j)
    (payload : It_payload_d p κ ell F)
    (active : It_active_d (ZFC.models_zf_l ZC) ω b c q j p) :
    ∃ v P' W' q' j' p' k e e' T₁ Q₁ G₁ E₁ A₁ K₁ T₂ Q₂ G₂ E₂ A₂ K₂ Hnew,
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q P W ∧ It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ ell F c q j ∧
      It_payload_d p κ ell F ∧ It_active_d (ZFC.models_zf_l ZC) ω b c q j p ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q' P' W' ∧ It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' ell' F' c' q' j' ∧
      It_payload_d p' κ' ell' F' ∧ It_active_d (ZFC.models_zf_l ZC) ω b' c' q' j' p' ∧
      Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω q q' P P' k ∧
      Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω b b' O O' σ ∧
      It_order_d v T₁ ∧ It_order_d v T₂ ∧
      It_extension_d s i β T Q G E v T₁ Q₁ G₁ E₁ ∧
      It_extension_d s i β U Q' G' E' v T₂ Q₂ G₂ E₂ ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Q₁ ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G₁ ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₁ ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) A₁ ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) K₁ ∧
      (∀ x d, Rd_entry_d x d Q₁ ↔ Rd_entry_d x d Q ∨ x = s ∧ d = q) ∧
      (∀ x y f, It_map_d G₁ x y f ↔ It_map_d G x y f ∨
        y = s ∧ ((x = s ∧ f = e) ∨ (x = β ∧ f = j))) ∧
      (∀ x d, Rd_entry_d x d E₁ ↔ Rd_entry_d x d E ∨ x = i ∧ d = p) ∧
      (∀ x d, Rd_entry_d x d A₁ ↔ Rd_entry_d x d A ∨ x = s ∧ d = c) ∧
      (∀ x d, Rd_entry_d x d K₁ ↔ Rd_entry_d x d K ∨ x = s ∧ d = degree) ∧
      (∀ x y f, It_map_d G₁ x y f → Rd_entry_d x y T₁) ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Q₂ ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G₂ ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₂ ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) A₂ ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) K₂ ∧
      (∀ x d, Rd_entry_d x d Q₂ ↔ Rd_entry_d x d Q' ∨ x = s ∧ d = q') ∧
      (∀ x y f, It_map_d G₂ x y f ↔ It_map_d G' x y f ∨
        y = s ∧ ((x = s ∧ f = e') ∨ (x = β ∧ f = j'))) ∧
      (∀ x d, Rd_entry_d x d E₂ ↔ Rd_entry_d x d E' ∨ x = i ∧ d = p') ∧
      (∀ x d, Rd_entry_d x d A₂ ↔ Rd_entry_d x d A' ∨ x = s ∧ d = c') ∧
      (∀ x d, Rd_entry_d x d K₂ ↔ Rd_entry_d x d K' ∨ x = s ∧ d = degree) ∧
      (∀ x y f, It_map_d G₂ x y f → Rd_entry_d x y T₂) ∧
      It_step_d (ZFC.models_zf_l ZC) ω T₁ Q₁ G₁ E₁ i s ∧ It_step_d (ZFC.models_zf_l ZC) ω T₂ Q₂ G₂ E₂ i s ∧
      Js_phalanx_applied_step_d T₁ Q₁ E₁ A₁ K₁ D i s β b c c q p κ ell F degree ∧
      Js_phalanx_applied_step_d T₂ Q₂ E₂ A₂ K₂ D' i s β b' c' c' q' p' κ' ell' F' degree ∧
      Js_cover_copy_successor_d T₁ T₂ D D' s ∧
      (∀ δ, M.mem δ s → It_limit_d T Q G δ → It_limit_d T₁ Q₁ G₁ δ) ∧
      (∀ δ, M.mem δ s → It_limit_d U Q' G' δ → It_limit_d T₂ Q₂ G₂ δ) ∧
      M.IsDomainOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) v Hnew ∧ Js_cover_copy_rows_d (ZFC.models_zf_l ZC) ω v Q₁ G₁ Q₂ G₂ Hnew ∧
      (∀ h f, Rd_entry_d h f Hnew ↔ Rd_entry_d h f H ∨ h = s ∧ f = k) ∧
      (∀ x y, M.mem x ell → Rd_entry_d x y σ → Rd_entry_d x y k) ∧
      Rd_entry_d ell ell' k := by
  have hπ := copy.typed β π c X R c' Y S rootCopy lowerRootRow upperRootRow
    mSource.1 mTarget.1
  have hσ := copy.typed i σ b O V b' O' V' ownerCopy lowerOwnerRow upperOwnerRow
    mOwner.1 mOwner'.1
  have locality := active.local_mem_l (ZFC.models_zf_l ZC) owner.omega owner.transitive mOwner payload
  obtain_dep ⟨P', W', q', j', k, _, targetModel, ultra', factor, _, _, fixed,
      fixedLength, _, commute, _⟩ :=
    ep_copy_successor_l ZC source target owner owner' leftAgree rightAgree rightInside
      rightBranches rightHierarchy rightPowers rightCover rightSmall ownerBranches'
      ownerPowers' ownerCover' mSource mTarget hπ rootCritical mOwner mOwner' hσ
      ownerCritical lengthImage extenderImage finiteMaps locality limitLength level mdl ultra
  have omegaImage := hσ.omega_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega owner.transitive owner'.transitive
    mOwner mOwner' owner.omega_mem
  have locality' := locality.map_l (ZFC.models_zf_l ZC) source.omega mOwner.1 mOwner'.1 hσ omegaImage
    ownerCritical lengthImage extenderImage
  obtain_dep ⟨B', B'O', power'⟩ := ownerPowers' KO' owner'.finite.mem_l
  have reverse : Ea_agree_d ω κ' O' Y :=
    fun n D C hn space sub => (rightAgree n D C hn space sub).symm
  have family := (locality'.measures_l (ZFC.models_zf_l ZC) owner'.omega (owner'.read_source_l (ZFC.models_zf_l ZC))
    owner'.code owner'.theory
    (sf_finite_power_l (ZFC.models_zf_l ZC) owner'.omega owner'.transitive owner'.code owner'.theory
      (owner'.finite_l (ZF.modelsKP (ZFC.models_zf_l ZC))) B'O' power')).transfer_l reverse
  have coherent := (locality'.coherent_l (ZFC.models_zf_l ZC) (owner'.read_source_l (ZFC.models_zf_l ZC)) owner'.code).transfer_l
    (ZFC.models_zf_l ZC) reverse
  obtain_dep ⟨p', payload', active'⟩ := ultra'.active_l (ZFC.models_zf_l ZC) (owner'.read_source_l (ZFC.models_zf_l ZC))
    mOwner' owner'.theory target mTarget locality' reverse family coherent
  obtain_dep ⟨v, T₁, Q₁, G₁, E₁, A₁, K₁, e, order, extension, models, maps, moves,
      applies, degrees, readQ, readG, readE, readA, readK, inOrder, _, _, step, row, readId⟩ :=
    lower.root_successor_rows_with_identity_l (ZFC.models_zf_l ZC) (degree := degree) source.omega previous root
      lowerOwnerRow lowerRootRow mdl.1 payload active
  obtain_dep ⟨v', T₂, Q₂, G₂, E₂, A₂, K₂, e', order', extension', models', maps', moves',
      applies', degrees', readQ', readG', readE', readA', readK', inOrder', _, _, step', row',
      readId'⟩ :=
    upper.root_successor_rows_with_identity_l (ZFC.models_zf_l ZC) (degree := degree) source.omega previous root
      upperOwnerRow upperRootRow targetModel.1 payload' active'
  have sameLength := Structure.SuccessorOf.eq (ZFC.models_zf_l ZC).1 extension.1 extension'.1
  subst v'
  have rightArrow := ultra'.elementary_l (ZFC.models_zf_l ZC) mTarget.1 targetModel.1
  obtain_dep ⟨Hnew, full, copiedRows, readH⟩ :=
    js_cover_copy_append_root_successor_rows_l (ZFC.models_zf_l ZC) (R := R) (S := S) lower upper
      extension.1 copy domain rootCopy hπ mdl.1 targetModel.1 rightArrow factor
      readQ readQ' readG readG' readId readId' commute
  have keep (δ : M.Domain) (hδ : M.mem δ s) (old : It_limit_d T Q G δ) :=
    js_cover_active_keep_old_limit_l ZC hδ old extension readQ
  have keep' (δ : M.Domain) (hδ : M.mem δ s) (old : It_limit_d U Q' G' δ) :=
    js_cover_active_keep_old_limit_l ZC hδ old extension' readQ'
  have geometry := row.copy_geometry_l row' (fun _ => rfl)
  exact ⟨v, P', W', q', j', p', k, e, e', T₁, Q₁, G₁, E₁, A₁, K₁, T₂, Q₂, G₂,
    E₂, A₂, K₂, Hnew, mdl, ultra, payload, active, targetModel, ultra', payload', active',
    factor, hσ, order, order', extension, extension', models.2.1, maps, moves,
    applies, degrees.2.1, readQ, readG, readE, readA, readK, inOrder,
    models'.2.1, maps', moves', applies', degrees'.2.1, readQ', readG',
    readE', readA', readK', inOrder', step, step', row, row', geometry, keep, keep', full,
    copiedRows, readH, fixed, fixedLength⟩

/-- 从原前缀的根/拥有者复制箭头和原坏树下一行的实际活动载荷出发，
    生成上下两条活动后继及同一张新增复制表。拥有者节点 `i` 不受极限限制。 -/
theoremₛ js_cover_special_copy_active_successor_l
    {ω a s i β T Q G E A K N L D U Q' G' E' A' K' N' L' D' H
      c c' b b' X R Y S O V O' V' KX KY KO KO' π σ κ κ' ell ell' F F'
      P W q j p degree W₀ : M.Domain}
    (lower : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a s T Q G E A K N L D)
    (upper : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a s U Q' G' E' A' K' N' L' D')
    (previous : M.SuccessorOf s i) (root : M.mem β a)
    (copy : Js_cover_copy_rows_d (ZFC.models_zf_l ZC) ω s Q G Q' G' H)
    (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) s H)
    (lowerRootRow : Rd_entry_d β c Q) (upperRootRow : Rd_entry_d β c' Q')
    (lowerOwnerRow : Rd_entry_d i b Q) (upperOwnerRow : Rd_entry_d i b' Q')
    (rootCopy : Rd_entry_d β π H) (ownerCopy : Rd_entry_d i σ H)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ KX X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' KY Y S)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ KO O V) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' KO' O' V')
    (mSource : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (mTarget : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c' Y S)
    (mOwner : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b O V) (mOwner' : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b' O' V')
    (rootCritical : Rd_entry_d κ κ' π) (ownerCritical : Rd_entry_d κ κ' σ)
    (lengthImage : Rd_entry_d ell ell' σ) (extenderImage : Rd_entry_d F F' σ)
    (leftAgree : Ea_agree_d ω κ X O) (rightAgree : Ea_agree_d ω κ' Y O')
    (rightInside : M.MemberSubset O' Y)
    (rightBranches : Sc_branch_d ω Y) (rightHierarchy : Sc_hierarchy_d Y)
    (rightPowers : Sc_power_d Y) (rightCover : Sc_cover_d Y)
    (rightSmall : Sh_source_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω Y)
    (ownerBranches' : Sc_branch_d ω O') (ownerPowers' : Sc_power_d O')
    (ownerCover' : Sc_cover_d O')
    (finiteMaps : Ea_maps_d ω κ X π σ)
    (limitLength : M.IsLimitOrdinal ell) (level : Er_level_d O ell W₀)
    (mdl : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q P W)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ ell F c q j)
    (payload : It_payload_d p κ ell F)
    (active : It_active_d (ZFC.models_zf_l ZC) ω b c q j p) :
    ∃ v P' W' q' j' p' k T₁ Q₁ G₁ E₁ A₁ K₁ T₂ Q₂ G₂ E₂ A₂ K₂ Hnew,
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q P W ∧ It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ ell F c q j ∧
      It_payload_d p κ ell F ∧ It_active_d (ZFC.models_zf_l ZC) ω b c q j p ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q' P' W' ∧ It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' ell' F' c' q' j' ∧
      It_payload_d p' κ' ell' F' ∧ It_active_d (ZFC.models_zf_l ZC) ω b' c' q' j' p' ∧
      Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω q q' P P' k ∧
      It_order_d v T₁ ∧ It_order_d v T₂ ∧
      It_extension_d s i β T Q G E v T₁ Q₁ G₁ E₁ ∧
      It_extension_d s i β U Q' G' E' v T₂ Q₂ G₂ E₂ ∧
      It_step_d (ZFC.models_zf_l ZC) ω T₁ Q₁ G₁ E₁ i s ∧ It_step_d (ZFC.models_zf_l ZC) ω T₂ Q₂ G₂ E₂ i s ∧
      Js_phalanx_applied_step_d T₁ Q₁ E₁ A₁ K₁ D i s β b c c q p κ ell F degree ∧
      Js_phalanx_applied_step_d T₂ Q₂ E₂ A₂ K₂ D' i s β b' c' c' q' p' κ' ell' F' degree ∧
      Js_cover_copy_successor_d T₁ T₂ D D' s ∧
      (∀ δ, M.mem δ s → It_limit_d T Q G δ → It_limit_d T₁ Q₁ G₁ δ) ∧
      (∀ δ, M.mem δ s → It_limit_d U Q' G' δ → It_limit_d T₂ Q₂ G₂ δ) ∧
      M.IsDomainOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) v Hnew ∧ Js_cover_copy_rows_d (ZFC.models_zf_l ZC) ω v Q₁ G₁ Q₂ G₂ Hnew ∧
      (∀ h f, Rd_entry_d h f Hnew ↔ Rd_entry_d h f H ∨ h = s ∧ f = k) ∧
      (∀ x y, M.mem x ell → Rd_entry_d x y σ → Rd_entry_d x y k) ∧
      Rd_entry_d ell ell' k := by
  obtain_dep ⟨v, P', W', q', j', p', k, _, _, T₁, Q₁, G₁, E₁, A₁, K₁,
      T₂, Q₂, G₂, E₂, A₂, K₂, Hnew, mdl, ultra, payload, active, targetModel, ultra',
      payload', active', factor, _, order, order', extension, extension', _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, step, step', row, row',
      geometry, keep, keep', full, copiedRows, readH, fixed, fixedLength⟩ :=
    js_cover_special_copy_active_successor_detailed_l ZC lower upper previous root copy domain
      lowerRootRow upperRootRow lowerOwnerRow upperOwnerRow rootCopy ownerCopy source target
      owner owner' mSource mTarget mOwner mOwner' rootCritical ownerCritical lengthImage
      extenderImage leftAgree rightAgree rightInside rightBranches rightHierarchy rightPowers
      rightCover rightSmall ownerBranches' ownerPowers' ownerCover' finiteMaps limitLength
      level mdl ultra payload active
  exact ⟨v, P', W', q', j', p', k, T₁, Q₁, G₁, E₁, A₁, K₁, T₂, Q₂, G₂, E₂,
    A₂, K₂, Hnew, mdl, ultra, payload, active, targetModel, ultra', payload', active',
    factor, order, order', extension, extension', step, step', row, row', geometry,
    keep, keep', full, copiedRows, readH, fixed, fixedLength⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
