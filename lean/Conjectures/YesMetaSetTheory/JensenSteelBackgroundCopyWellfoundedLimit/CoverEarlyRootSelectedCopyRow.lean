import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.ArchivedPassiveLimit.CoverEarlyRootExistentialQuotientRow

/-! # Claim 5.23：有界规范见证的选中复制行

第 63 轮的商行定理要求一个实际目标复制行。这里从真实规范配对名字出发，
用既有根图复制构造该行，再把固定原赋值中的同坐标条目送入商行定理。
最后的消费者只处理已经指定的规范目标见证；它不声称任意满足存在矩阵的
见证都已被选中。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 一份规范配对名字决定一条真实的目标复制行。

源图与源商代表直接来自 `copy.value`。有限支撑、两个参数和源函数分别沿
既有所属腿图与根图搬运；`js_early_skolem_internal_jensen_graph_copy_l`
产生目标规范图及根复制关系，最后 `copy.copies` 给出同一目标商值。 -/
theoremₛ js_early_skolem_value_copy_target_row_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W
      J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α β γ δ L P c₀ d₀ R₀ S₁ u₀ u₁ H H' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T') (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (length : Rd_entry_d ℓ ℓ' σ)
    (family : Em_source_d ω κ ℓ X F) (family' : Em_source_d ω κ ℓ' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀)
    (limit : Di_limit_d A₀ p₀ T₀ S₀ q C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ' Y S F' J' O' Z₀' A₀' p₀' T₀' S₀')
    (limit' : Di_limit_d A₀' p₀' T₀' S₀' q' C' W')
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d₀ Y B S₁)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d₀ S₁ π sx.1 sy.1)
    (uu : Rd_entry_d u₀ u₁ π)
    (copy : Js_early_skolem_value_copy_d (ZF.modelsKP Z)
      ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H') :
    ∃ n D v v' f g a a' i i',
      M.mem n ω ∧ Fn0_d n ℓ v ∧ Ep_space_d κ n D ∧
      M.mem a X ∧ M.mem i X ∧
      Js_early_skolem_graph_d (ZF.modelsKP Z) D A X L u₀ a i f ∧
      Ep_repr_d q v f H ∧
      Rd_entry_d v v' σ ∧ Rd_entry_d a a' π ∧ Rd_entry_d i i' π ∧
      Js_early_skolem_graph_d (ZF.modelsKP Z) D B Y P u₁ a' i' g ∧
      Js_early_root_rep_d π D Y f g ∧ Ep_repr_d q' v' g H' ∧
      Nonempty (Js_early_skolem_canonical_witness_support_d (ZF.modelsKP Z)
        ω κ ℓ ℓ' X Y A B L P u₀ u₁ q q' π σ H H') := by
  obtain_dep ⟨n, hn, D, v, f, a, aX, i, iX, fv, space, ff, rep⟩ := copy.value
  have alg := owner.algebra_l (ZF.modelsKP Z)
  have vN := sc_finite_function_l (ZF.modelsKP Z) owner.omega owner.transitive alg.pair alg.union
    owner.omega_mem (owner.transitive ℓ (map.1.1.input_mem_of_pairMember length)) hn fv
  obtain_dep ⟨v', _, vv⟩ := map.1.1.2.2 v vN
  obtain_dep ⟨a', _, aa⟩ := root.1.1.2.2 a aX
  obtain_dep ⟨i', _, ii⟩ := root.1.1.2.2 i iX
  have fX := (rep.source_l Z family system limit).1
  obtain_dep ⟨g, _, gg, fg, _⟩ :=
    js_early_skolem_internal_jensen_graph_copy_l Z
      source target mx my root crit oa hx ob hy og hl od hp sx sy skolem uu aa ii
      hn space fX ff
  have rep' := copy.copies n D v f a i a' i' v' g
    hn fv space ff rep aa ii vv gg fg
  have nn := map.natural_l Z owner.omega owner.transitive owner'.transitive
    mn mn' owner.omega_mem n hn
  have fv' := (map.function_l Z owner.omega owner.transitive owner'.transitive
    mn mn' nn length vv).mp fv
  have witness : Js_early_skolem_canonical_witness_support_d (ZF.modelsKP Z)
      ω κ ℓ ℓ' X Y A B L P u₀ u₁ q q' π σ H H' :=
    ⟨n, v, v', D, a, a', i, i', f, g, hn, fv, fv', space, aX, iX,
      ff, rep, vv, aa, ii, gg, rep'⟩
  exact ⟨n, D, v, v', f, g, a, a', i, i',
    hn, fv, space, aX, iX, ff, rep, vv, aa, ii, gg, fg, rep', ⟨witness⟩⟩

/-- 固定原赋值把选中规范配对的复制行送入第 63 轮商行定理。

这里不量化任意存在见证。`sourceEntry` 与 `targetEntry` 是固定赋值在同一
坐标上的真实条目；商行定理只在这条已构造的选中复制行上给出运输三元组。 -/
theoremₛ js_early_skolem_selected_quotient_transport_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W
      J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α β γ δ L P c₀ d₀ R₀ S₁ u₀ u₁ sourceValue targetValue
      U U' e f₀ g₀ i : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T') (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (length : Rd_entry_d ℓ ℓ' σ)
    (family : Em_source_d ω κ ℓ X F) (family' : Em_source_d ω κ ℓ' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀)
    (limit : Di_limit_d A₀ p₀ T₀ S₀ q C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ' Y S F' J' O' Z₀' A₀' p₀' T₀' S₀')
    (limit' : Di_limit_d A₀' p₀' T₀' S₀' q' C' W')
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d₀ Y B S₁)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d₀ S₁ π sx.1 sy.1)
    (uu : Rd_entry_d u₀ u₁ π)
    (copy : Js_early_skolem_value_copy_d (ZF.modelsKP Z)
      ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e U U')
    (sourceFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f₀ ω U) (targetFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) g₀)
    (assign : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₀ g₀)
    (sourceEntry : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i sourceValue f₀)
    (targetEntry : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i targetValue g₀)
    (hi : M.mem i ω) :
    M.mem sourceValue U ∧ Rd_entry_d sourceValue targetValue e ∧
      Js_early_skolem_value_copy_d (ZF.modelsKP Z)
        ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue := by
  obtain_dep ⟨n, D, v, v', f, g, a, a', j, j',
      hn, fv, space, _, _, ff, rep, vv, aa, jj, gg, fg, repY, _⟩ :=
    js_early_skolem_value_copy_target_row_l Z
      source target mx my root crit owner owner' mn mn' map length
      family family' system limit system' limit' oa hx ob hy og hl od hp
      sx sy skolem uu copy
  have targetPair := js_early_skolem_pair_of_assignment_entries_l Z
    bij.1.1 sourceFn targetFn assign sourceEntry targetEntry hi
  obtain_dep ⟨_, transported⟩ := js_early_skolem_transport_of_copy_row_l Z
    owner owner' mn mn' map length family' system' limit' copy bij targetPair
    hn fv space aa jj vv ff rep gg fg repY
  exact transported

/-- 从真实有界规范见证生产者取得选中配对，并准备固定赋值上的运输。

本定理实际调用第 61 轮的有界 Jensen 最小式生产者，不把规范配对名字作为
前提。最后的回调只要求固定赋值已经含有这对选中值；它不声称其他满足矩阵的
见证也等于该目标值。 -/
theoremₛ js_early_skolem_bounded_selected_assignment_row_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W
      J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α β γ δ L P c₀ d₀ R₀ S₁ ρ u₀ u₁ a i n v D U
      V₀ V₁ e f₀ g₀ k : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T') (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (agree : Ea_agree_d ω κ X N) (agree' : Ea_agree_d ω κ Y N')
    (length : Rd_entry_d ℓ ℓ' σ) (fF : Rd_entry_d F F' σ)
    (family : Em_source_d ω κ ℓ X F) (family' : Em_source_d ω κ ℓ' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀)
    (limit : Di_limit_d A₀ p₀ T₀ S₀ q C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ' Y S F' J' O' Z₀' A₀' p₀' T₀' S₀')
    (limit' : Di_limit_d A₀' p₀' T₀' S₀' q' C' W')
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (targetLevel : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (orderValue : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (targetOrder : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d₀ Y B S₁)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d₀ S₁ π sx.1 sy.1)
    (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (uu : Rd_entry_d u₀ u₁ π)
    (hA : M.mem A X) (hu : M.mem u₀ X)
    (hn : M.mem n ω) (vJ : M.mem v J) (vf : Fn0_d n ℓ v)
    (space : Ep_space_d κ n D) (hD : M.mem D X) (hU : M.mem U X)
    (ha : M.mem a X) (hi : M.mem i X)
    (rows : ∀ s, M.mem s D → ∃ r, M.mem r X ∧
      Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u₀ a i s r)
    (total : ∀ s, M.mem s D → ∃ x, M.mem x U ∧
      Ra_sw_val_d (ZF.modelsKP Z) A X L u₀ a i s x)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e V₀ V₁)
    (sourceFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f₀ ω V₀) (targetFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) g₀)
    (assign : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₀ g₀) (hk : M.mem k ω) :
    ∃ H H', M.mem H C ∧ M.mem H' C' ∧
      Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H' ∧
      Js_early_skolem_value_copy_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H' ∧
      (M.PairMember (kp_pair_l (ZF.modelsKP Z)) k H f₀ → M.PairMember (kp_pair_l (ZF.modelsKP Z)) k H' g₀ →
        M.mem H V₀ ∧ Rd_entry_d H H' e ∧
          Js_early_skolem_value_copy_d (ZF.modelsKP Z)
            ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H') := by
  obtain_dep ⟨H, H', hHC, hC', known, copy⟩ :=
    js_early_skolem_first_jensen_name_match_l Z
      source target mx my root crit owner owner' mn mn' map κfixed low agree agree'
      length fF family family' system limit system' limit' theory
      oa level ob targetLevel og orderValue od targetOrder sx sy skolem projectum lt uu
      hA hu hn vJ vf space hD hU ha hi rows total
  refine ⟨H, H', hHC, hC', known, copy, ?_⟩
  intro sourceEntry targetEntry
  exact js_early_skolem_selected_quotient_transport_l Z
    source target mx my root crit owner owner' mn mn' map length
    family family' system limit system' limit' oa level ob targetLevel og orderValue od targetOrder
    sx sy skolem uu copy bij sourceFn targetFn assign sourceEntry targetEntry hk

/-- 只消费已选中规范见证的存在指令情形。

与第 62 轮对每个目标见证要求 `transported` 的入口不同，本定理固定
`targetValue`，读取它真实的赋值更新与目标矩阵真值。从规范配对名字和根图
构造规范见证支撑，再沿用同一规范见证消费者转移源矩阵真值。 -/
theoremₛ js_cover_early_root_existential_selected_copy_row_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W
      J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α β γ δ L P c₀ d₀ R₀ S₁ ρ u₀ u₁ sourceValue knownTarget targetValue
      U U' cu cu' RU SU e E₀ E₁ ν Fₚ r₀ o i s f₀ g₀ g₁ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T') (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (agree : Ea_agree_d ω κ X N) (agree' : Ea_agree_d ω κ Y N')
    (length : Rd_entry_d ℓ ℓ' σ) (fF : Rd_entry_d F F' σ)
    (family : Em_source_d ω κ ℓ X F) (family' : Em_source_d ω κ ℓ' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀)
    (limit : Di_limit_d A₀ p₀ T₀ S₀ q C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ' Y S F' J' O' Z₀' A₀' p₀' T₀' S₀')
    (limit' : Di_limit_d A₀' p₀' T₀' S₀' q' C' W')
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d₀ Y B S₁)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d₀ S₁ π sx.1 sy.1)
    (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (uu : Rd_entry_d u₀ u₁ π)
    (copy : Js_early_skolem_value_copy_d (ZF.modelsKP Z)
      ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue)
    (known : Js_early_skolem_match_d (ZF.modelsKP Z)
      ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue knownTarget)
    (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu U RU) (dst : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu' U' SU)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e U U') (transfer : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cu cu' U U' e)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω ν Fₚ) (instruction : Rd_entry_d r₀ o Fₚ)
    (existsOp : Sop_d (kp_pair_l (ZF.modelsKP Z)) 3 o i s)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₀ ω U) (hE' : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₁ ω U')
    (hf : M.mem f₀ E₀) (hg : M.mem g₀ E₁) (assign : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₀ g₀)
    (sourceEntry : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i sourceValue f₀)
    (targetEntry : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i targetValue g₀)
    (hi : M.mem i ω)
    (targetUpdate : Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i targetValue g₁)
    (targetTrace : Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν s g₁) :
    knownTarget = targetValue ∧
      ∃ f₁,
        Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue ∧
        Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f₀ i sourceValue f₁ ∧
        Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i targetValue g₁ ∧
        Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₁ g₁ ∧
        Ssat_d (kp_pair_l (ZF.modelsKP Z)) U RU E₀ Fₚ ν s f₁ ∧ Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν s g₁ := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨witness⟩⟩ :=
    js_early_skolem_value_copy_target_row_l Z
      source target mx my root crit owner owner' mn mn' map length
      family family' system limit system' limit' oa hx ob hy og hl od hp sx sy skolem uu copy
  have sourceFn := (hE f₀).mp hf
  have targetFn := (hE' g₀).mp hg
  have sourcePair := js_early_skolem_pair_of_assignment_entries_l Z
    bij.1.1 sourceFn targetFn.1 assign sourceEntry targetEntry hi
  have sourceMember := sourceFn.output_mem_of_pairMember sourceEntry
  have targetMember := targetFn.output_mem_of_pairMember targetEntry
  exact js_cover_early_root_existential_canonical_witness_l Z
    source target mx my root crit owner owner' mn mn' map κfixed low agree agree'
    length fF family family' system limit system' limit'
    oa hx ob hy og hl od hp sx sy skolem projectum lt uu known witness
    src dst bij transfer program instruction existsOp hE hE' hf hg assign
    sourceMember targetMember sourcePair targetUpdate targetTrace

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
