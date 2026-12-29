import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverReflectedShortPrototypeOwnerTrace

/-! # Claim 5.12 度零短源的原始父超幂装配

Round 68 的 `short_degree_zero_height_of_owner_trace_l` 已经删除 owner 低秩
前提，但仍把完整原型 `It_ultra_d I ω μ L F p dprot jprot` 当作前提，而该
前提与同字面源的完整比较 `Ep_limit_d` 互相等价。本文件删除这个前提。

父超幂的全部好行由反射构造给出的实际完整源与测度族重新装配：同一个
`Ep_source_d`、同一个完整测度图 `F` 的完整系统、其有向极限、极限模型码
和初等性都在本文件内构造，不要求任何良基性。良基性只由一个保持原名称
序的注入给出：该注入把父直极限的内部关系送进一个已认证模型的隶属关系，
而目标模型的良基性由它自己的模型码读出，不作为前提出现。

好行与良基性齐备后立即调用原生坍塌装配 `ep_collapse_l` 与
`it_ultra_exists_l`，在同一字面源、同一完整测度图上产生真正的原生原型
及其下一步源。Round 68 的 owner 迹因子随后消费这个原型，度零短源高度定理
的最终形式因此不再接收完整原型。

这里仍不声称短商良基性，也不把短商良基性或完整原型改名为另一个前提：
本文件唯一新增的前提是父直极限到已认证模型的名称序注入，它不含坍塌图、
双射、常值图或下一步源。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 反射构造给出的实际完整源与完整测度族产生父超幂的全部好行：完整系统、
    其有向极限、极限模型码和初等性。这里不要求任何良基性，也不要求短迹
    系统或短商。 -/
theoremₛ js_cover_parent_ultrapower_rows_l
    {ω μ K L X R F : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F) :
    ∃ J O Z₀ A p T S q c C V,
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X R F J O Z₀ A p T S ∧ Di_limit_d A p T S q C V ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C V ∧ Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω O A p T S :=
  ep_ultrapower_l Z source family coherent

/-- 保持原名称序的注入把一个直极限的内部关系送进已认证模型的隶属关系。
    目标模型的内部良基性由它自己的模型码读出，因此这里既不假设目标良基
    性，也不假设源关系良基性；结论是极限关系本身的内部良基性。 -/
theoremₛ js_cover_certified_injection_wf_l
    {C V g dt Yt St : M.Domain}
    (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) dt Yt St)
    (injection : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g C Yt)
    (order : ∀ E H y z, Rd_entry_d E y g → Rd_entry_d H z g →
      (Rd_entry_d E H V ↔ M.mem y z)) :
    Wf_rel_d C V := by
  have target : Wf_rel_d Yt St := by
    intro B _ hn
    obtain_dep ⟨x, hx, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) hn
    exact ⟨x, hx, fun y hy hyx => least y hy (((targetCode.2 y x).mp hyx).2.2)⟩
  apply wf_of_map_l Z target (fn0_of_function_l (ZF.modelsKP Z) injection.1)
  intro a b x y hab hax hby
  exact (targetCode.2 x y).mpr ⟨injection.1.output_mem_of_pairMember hax,
    injection.1.output_mem_of_pairMember hby, (order a b x y hax hby).mp hab⟩

/-- 父超幂的原生坍塌装配。好行来自实际完整源与测度族；只要这些好行的
    良基性可用，就立即调用 `ep_collapse_l` 得到坍塌证书，并组装完整极限，
    再由 `it_ultra_exists_l` 产生同一字面源、同一完整测度图的原生原型
    及其下一步源。 -/
theoremₛ js_cover_parent_native_prototype_l
    {ω μ K L X R F c : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (wellFounded : ∀ J₀ O₀ Z₀ A₀ p₀ T₀ S₀ q₀ c₀ C₀ V₀,
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X R F J₀ O₀ Z₀ A₀ p₀ T₀ S₀ →
      Di_limit_d A₀ p₀ T₀ S₀ q₀ C₀ V₀ →
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c₀ C₀ V₀ → Wf_rel_d C₀ V₀) :
    ∃ d j, It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j ∧ It_source_d Z ω d := by
  obtain_dep ⟨J₀, O₀, Z₀, A₀, p₀, T₀, S₀, q₀, c₀, C₀, V₀, system, limit, model, elementary⟩ :=
    js_cover_parent_ultrapower_rows_l Z source family coherent
  have wf := wellFounded J₀ O₀ Z₀ A₀ p₀ T₀ S₀ q₀ c₀ C₀ V₀ system limit model
  have collapse := ep_collapse_l Z source family system limit model elementary wf
  have built : Ep_limit_d Z ω μ L X R F :=
    ⟨J₀, O₀, Z₀, A₀, p₀, T₀, S₀, q₀, c₀, C₀, V₀, system, limit, model, wf, elementary, collapse⟩
  exact it_ultra_exists_l Z sourceCode built

/-- 父直极限到已认证模型的名称序注入产生父超幂的原生原型。注入逐行保持
    并反映极限关系到目标隶属关系；目标模型的良基性由其模型码给出。 -/
theoremₛ js_cover_parent_native_prototype_of_name_order_l
    {ω μ K L X R F c dt Yt St : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) dt Yt St)
    (nameOrder : ∀ J₀ O₀ Z₀ A₀ p₀ T₀ S₀ q₀ c₀ C₀ V₀,
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X R F J₀ O₀ Z₀ A₀ p₀ T₀ S₀ →
      Di_limit_d A₀ p₀ T₀ S₀ q₀ C₀ V₀ →
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c₀ C₀ V₀ →
      ∃ g, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g C₀ Yt ∧
        ∀ E H y z, Rd_entry_d E y g → Rd_entry_d H z g → (Rd_entry_d E H V₀ ↔ M.mem y z)) :
    ∃ d j, It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j ∧ It_source_d Z ω d := by
  refine js_cover_parent_native_prototype_l Z source family coherent sourceCode ?_
  intro J₀ O₀ Z₀ A₀ p₀ T₀ S₀ q₀ c₀ C₀ V₀ system limit model
  obtain ⟨g, injection, order⟩ := nameOrder J₀ O₀ Z₀ A₀ p₀ T₀ S₀ q₀ c₀ C₀ V₀ system limit model
  exact js_cover_certified_injection_wf_l Z targetCode injection order

/-- 度零短源高度定理的原始父超幂版本。最终定理不再接收完整原型
    `It_ultra_d`；父超幂的原生原型由实际完整源、完整测度族、已认证目标
    模型和名称序注入在本文件内构造，再交给 Round 68 的 owner 迹因子。
    结论形状、短 `It_ultra_d`、目标码与高度读回均未降低。 -/
theoremₛ Js_cover_prototype_ordinal_table_d.short_degree_zero_height_of_original_parent_l
    {ω α s t C E N Q Hcut A B Heights L J P Ω D β δ p μ K X R F π N₀ V₀
      projecta projectum lam degree dt Yt St : M.Domain}
    (tables : Js_cover_prototype_tables_d Z ω α B A Heights L J P)
    (cuts : Js_cover_cut_tables_d Z α s t C E N Q Hcut A B)
    (heights : Js_cover_prototype_ordinal_table_d Z ω α P Ω D)
    (heightRow : Rd_entry_d β δ D) (sourceRow : Rd_entry_d β p P)
    (nextCardinalRow : Rd_entry_d β lam A)
    (short : M.mem δ Ω) (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) p X R) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (family : Em_source_d ω μ L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (reflection : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N₀ V₀)
    (cardinalInHull : ∀ κ, Rd_entry_d β κ C → M.mem κ N₀)
    (imageBounds : ∀ κ θ, Rd_entry_d β κ C → Rd_entry_d κ θ π →
      M.MemberSubset θ L ∧ M.mem θ Ω)
    (degreeEmpty : ∀ x, ¬ M.mem x degree)
    (zeroDegree : Js_cover_largest_degree_d ω projecta projectum lam degree)
    (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) dt Yt St)
    (nameOrder : ∀ J₀ O₀ Z₀ A₀ p₀ T₀ S₀ q₀ c₀ C₀ V₀,
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X R F J₀ O₀ Z₀ A₀ p₀ T₀ S₀ →
      Di_limit_d A₀ p₀ T₀ S₀ q₀ C₀ V₀ →
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c₀ C₀ V₀ →
      ∃ g, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g C₀ Yt ∧
        ∀ E H y z, Rd_entry_d E y g → Rd_entry_d H z g → (Rd_entry_d E H V₀ ↔ M.mem y z)) :
    ∃ κ θ slots G d Y S j height,
      Rd_entry_d β κ C ∧ Rd_entry_d κ θ π ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω θ slots ∧
      (∀ a U, Rd_entry_d a U G ↔ M.mem a slots ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
        ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ G p d j ∧
      M.IsOrdinal height ∧ M.mem height Ω ∧
      ∀ x, M.mem x height ↔ M.mem x Y ∧ M.IsOrdinal x := by
  obtain_dep ⟨dprot, jprot, prototype, _⟩ :=
    js_cover_parent_native_prototype_of_name_order_l Z source family coherent sourceCode
      targetCode nameOrder
  have wellFounded : ∀ κ θ slots G, Rd_entry_d β κ C → Rd_entry_d κ θ π →
      (∀ a U, Rd_entry_d a U G ↔ M.mem a slots ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
        ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀) →
      ∀ J₀ O₀ Z₀ A₀ p₀ T₀ S₀ q Y₀ V,
        Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ X R G J₀ O₀ Z₀ A₀ p₀ T₀ S₀ →
        Di_limit_d A₀ p₀ T₀ S₀ q Y₀ V → Wf_rel_d Y₀ V := by
    intro κ θ slots G cardinal image rows J₀ O₀ Z₀ A₀ p₀ T₀ S₀ q Y₀ V system limit
    exact js_cover_owner_trace_prototype_restricted_wf_l Z source family coherent
      (imageBounds κ θ cardinal image).1 sourceCode prototype rows system limit
  exact Js_cover_prototype_ordinal_table_d.short_degree_zero_height_l Z tables cuts heights
    heightRow sourceRow nextCardinalRow short background sourceCode source family coherent
    reflection cardinalInHull imageBounds degreeEmpty zeroDegree wellFounded

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
