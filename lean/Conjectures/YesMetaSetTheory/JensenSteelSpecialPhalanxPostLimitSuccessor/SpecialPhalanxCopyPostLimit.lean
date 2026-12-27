import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxPostLimitSuccessor.SpecialPhalanxCopySuccessorRows
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxPostLimitSuccessor.SpecialPhalanxCopyOrder
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CopySuccessor

/-! # 特殊复制在极限之后的活动后继

Jensen–Steel 5.16、MSS 3.17。读取极限模型的原复制图作为扩张子的拥有者图，
并读取早根的原复制图作为实际施加源的图。普通超幂的两条常值嵌入和移位
因子加入同一对树与同一张对象复制表，保留原极限的代表覆盖。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

private theoremₛ js_cover_owned_ultra_operation_l
    {ω κ ell F K J N T X R b c q j : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K N T) (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ J X R)
    (mOwner : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b N T) (mSource : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R)
    (hP : ∃ B, M.mem B N ∧ FilterZF.Source_d N K B)
    (agree : Ea_agree_d ω κ X N) (locality : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω N T κ ell F)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ ell F c q j) :
    ∃ p, It_payload_d p κ ell F ∧ It_active_d (ZFC.models_zf_l ZC) ω b c q j p := by
  obtain_dep ⟨B, hBN, pow⟩ := hP
  have reverse : Ea_agree_d ω κ N X := fun n D C hn space sub => (agree n D C hn space sub).symm
  have family := (locality.measures_l (ZFC.models_zf_l ZC) owner.omega (owner.read_source_l (ZFC.models_zf_l ZC)) owner.code owner.theory
    (sf_finite_power_l (ZFC.models_zf_l ZC) owner.omega owner.transitive owner.code owner.theory (owner.finite_l (ZF.modelsKP (ZFC.models_zf_l ZC))) hBN pow)).transfer_l reverse
  have coherent := (locality.coherent_l (ZFC.models_zf_l ZC) (owner.read_source_l (ZFC.models_zf_l ZC)) owner.code).transfer_l (ZFC.models_zf_l ZC) reverse
  exact ultra.active_l (ZFC.models_zf_l ZC) (owner.read_source_l (ZFC.models_zf_l ZC)) mOwner owner.theory source mSource locality reverse family coherent

include ZC in
private theoremₛ js_cover_keep_old_limit_l
    {s i β T Q G E v T₁ Q₁ G₁ E₁ b : M.Domain}
    (hi : M.mem i s) (old : It_limit_d T Q G i)
    (extension : It_extension_d s i β T Q G E v T₁ Q₁ G₁ E₁)
    (readQ : ∀ h d, Rd_entry_d h d Q₁ ↔ Rd_entry_d h d Q ∨ h = s ∧ d = b) :
    It_limit_d T₁ Q₁ G₁ i := by
  intro c X R row pair y hy
  have previous := ((readQ i c).mp row).resolve_right (fun h => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) s (h.1 ▸ hi))
  obtain_dep ⟨k, ki, onBranch, f, leg, x, xy⟩ := old c X R previous pair y hy
  exact ⟨k, ki, (extension.2.1 k i).mpr (Or.inl onBranch), f,
    (extension.2.2.2.1 k i f hi).mpr leg, x, xy⟩

/-- 在完成极限回放的前缀上，追加一次以极限为拥有者、以同一早根为
    施加前驱的零度普通超幂。两侧的实际 `It_step_d` 和更新后的对象复制表
    共同使用这次超幂产生的模型、常值嵌入和移位图。 -/
theoremₛ js_cover_special_copy_post_limit_l
    {ω a s i β T Q G E A K N L D U Q' G' E' A' K' N' L' D' H
      c c' b b' X R Y S O V O' V' KX KY KO KO' π σ κ κ' ell ell' F F' W₀ : M.Domain}
    (lower : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a s T Q G E A K N L D)
    (upper : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a s U Q' G' E' A' K' N' L' D')
    (previous : M.SuccessorOf s i) (root : M.mem β a)
    (lowerLimit : It_limit_d T Q G i) (upperLimit : It_limit_d U Q' G' i)
    (copy : Js_cover_copy_rows_d (ZFC.models_zf_l ZC) ω s Q G Q' G' H) (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) s H)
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
    (leftInside : M.MemberSubset O X) (rightInside : M.MemberSubset O' Y)
    (leftBranches : Sc_branch_d ω X) (leftHierarchy : Sc_hierarchy_d X)
    (leftPowers : Sc_power_d X) (leftCover : Sc_cover_d X) (leftSmall : Sh_source_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω X)
    (rightBranches : Sc_branch_d ω Y) (rightHierarchy : Sc_hierarchy_d Y)
    (rightPowers : Sc_power_d Y) (rightCover : Sc_cover_d Y) (rightSmall : Sh_source_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω Y)
    (ownerBranches : Sc_branch_d ω O) (ownerPowers : Sc_power_d O)
    (ownerBranches' : Sc_branch_d ω O') (ownerPowers' : Sc_power_d O') (ownerCover' : Sc_cover_d O')
    (finiteMaps : Ea_maps_d ω κ X π σ) (locality : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω O V κ ell F)
    (limitLength : M.IsLimitOrdinal ell) (level : Er_level_d O ell W₀) :
    ∃ v degree P W q j p P' W' q' j' p' k T₁ Q₁ G₁ E₁ A₁ K₁ T₂ Q₂ G₂ E₂ A₂ K₂ Hnew,
      (∀ x, ¬ M.mem x degree) ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q P W ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q' P' W' ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ ell F c q j ∧ It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' ell' F' c' q' j' ∧
      Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω q q' P P' k ∧
      It_order_d v T₁ ∧ It_order_d v T₂ ∧
      It_extension_d s i β T Q G E v T₁ Q₁ G₁ E₁ ∧
      It_extension_d s i β U Q' G' E' v T₂ Q₂ G₂ E₂ ∧
      It_limit_d T₁ Q₁ G₁ i ∧ It_limit_d T₂ Q₂ G₂ i ∧
      It_step_d (ZFC.models_zf_l ZC) ω T₁ Q₁ G₁ E₁ i s ∧ It_step_d (ZFC.models_zf_l ZC) ω T₂ Q₂ G₂ E₂ i s ∧
      Js_phalanx_applied_step_d T₁ Q₁ E₁ A₁ K₁ D i s β b c c q p κ ell F degree ∧
      Js_phalanx_applied_step_d T₂ Q₂ E₂ A₂ K₂ D' i s β b' c' c' q' p' κ' ell' F' degree ∧
      Js_cover_copy_successor_d T₁ T₂ D D' s ∧
      M.IsDomainOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) v Hnew ∧ Js_cover_copy_rows_d (ZFC.models_zf_l ZC) ω v Q₁ G₁ Q₂ G₂ Hnew ∧
      (∀ h f, Rd_entry_d h f Hnew ↔ Rd_entry_d h f H ∨ h = s ∧ f = k) ∧
      (∀ x y, M.mem x ell → Rd_entry_d x y σ → Rd_entry_d x y k) ∧ Rd_entry_d ell ell' k := by
  have hπ := copy.typed β π c X R c' Y S rootCopy lowerRootRow upperRootRow mSource.1 mTarget.1
  have hσ := copy.typed i σ b O V b' O' V' ownerCopy lowerOwnerRow upperOwnerRow mOwner.1 mOwner'.1
  obtain_dep ⟨B, hB, powerB⟩ := ownerPowers KO owner.finite.mem_l
  obtain_dep ⟨P, W, d, q, j, _, _, ultra, mApplied, successor, _⟩ := locality.node_l ZC
    source owner leftBranches leftHierarchy leftPowers leftCover leftSmall leftInside leftAgree ownerBranches hB powerB
  have sameModel := (smem_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC).1 mApplied mSource).1
  subst d
  obtain_dep ⟨P', W', q', j', k, _, successor', ultra', factor, _, _, fixed, fixedLength, _, commute, _⟩ :=
    ep_copy_successor_l ZC source target owner owner' leftAgree rightAgree rightInside
      rightBranches rightHierarchy rightPowers rightCover rightSmall ownerBranches' ownerPowers' ownerCover'
      mSource mTarget hπ rootCritical mOwner mOwner' hσ ownerCritical lengthImage extenderImage
      finiteMaps locality limitLength level successor ultra
  have omegaImage := hσ.omega_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) source.omega owner.transitive owner'.transitive mOwner mOwner' owner.omega_mem
  have locality' := locality.map_l (ZFC.models_zf_l ZC) source.omega mOwner.1 mOwner'.1 hσ omegaImage ownerCritical lengthImage extenderImage
  obtain_dep ⟨p, payload, active⟩ := js_cover_owned_ultra_operation_l ZC owner source mOwner mSource
    ⟨B, hB, powerB⟩ leftAgree locality ultra
  obtain_dep ⟨p', payload', active'⟩ := js_cover_owned_ultra_operation_l ZC owner' target mOwner' mTarget
    (ownerPowers' KO' owner'.finite.mem_l) rightAgree locality' ultra'
  obtain_dep ⟨degree, zero, _⟩ := source.omega.1.1
  obtain_dep ⟨v, T₁, Q₁, G₁, E₁, A₁, K₁, e, order, extension, _, _, _, _, _,
    readQ, readG, _, _, _, _, _, _, step, row, readId⟩ := lower.root_successor_rows_with_identity_l (ZFC.models_zf_l ZC)
      (degree := degree) source.omega previous root lowerOwnerRow lowerRootRow successor.1 payload active
  obtain_dep ⟨v', T₂, Q₂, G₂, E₂, A₂, K₂, e', order', extension', _, _, _, _, _,
    readQ', readG', _, _, _, _, _, _, step', row', readId'⟩ := upper.root_successor_rows_with_identity_l (ZFC.models_zf_l ZC)
      (degree := degree) source.omega previous root upperOwnerRow upperRootRow successor'.1 payload' active'
  have sameLength := Structure.SuccessorOf.eq (ZFC.models_zf_l ZC).1 extension.1 extension'.1
  subst v'
  have rightArrow := ultra'.elementary_l (ZFC.models_zf_l ZC) mTarget.1 successor'.1
  obtain_dep ⟨Hnew, full, copied, readH⟩ := js_cover_copy_append_root_successor_rows_l (ZFC.models_zf_l ZC)
    (R := R) (S := S) lower upper extension.1 copy domain rootCopy hπ successor.1 successor'.1
    rightArrow factor readQ readQ' readG readG' readId readId' commute
  have keep := js_cover_keep_old_limit_l ZC previous.predecessor_mem lowerLimit extension readQ
  have keep' := js_cover_keep_old_limit_l ZC previous.predecessor_mem upperLimit extension' readQ'
  have geometry := row.copy_geometry_l row' (fun _ => rfl)
  exact ⟨v, degree, P, W, q, j, p, P', W', q', j', p', k, T₁, Q₁, G₁, E₁, A₁, K₁, T₂, Q₂, G₂, E₂, A₂, K₂, Hnew,
    zero, successor, successor', ultra, ultra', factor, order, order', extension, extension', keep, keep',
    step, step', row, row', geometry, full, copied, readH, fixed, fixedLength⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
