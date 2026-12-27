import Conjectures.YesMetaSetTheory.JensenSteelCoveringGeneratedReplacementChain.CoverReplacementGeneratedTable
import Conjectures.YesMetaSetTheory.JensenSteelCoveringGeneratedReplacementChain.CoverReplacementClosed

/-! # 从原载荷生成并复合有界 ω 闭情形的替换链

沿严格下降的原型编号反向施加扩张子。从原前驱表取得两侧载荷，上方所属源的
有界 ω 闭性证明本次原商良基。每步把实际移位放进新节点，再组装两侧入腿。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 每次施加所需的原源、共同测试和所属源数据。其量词以该步的实际输入节点
    为限，证书中的有限幂测试用于构造移位，所属源用于证明原上方商良基。 -/
structure Js_replacement_closed_inputs_d
    (ω κ κ' L L' F F' X R Y S χ U' T' r : M.Domain) : Prop where
  sources : ∃ K K', Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K X R ∧ Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' K' Y S
  tests : ∃ D, (∀ x y, M.mem x D → (Rd_entry_d x y χ ↔ Rd_entry_d x y r)) ∧
    M.mem κ D ∧ (∀ s A B, M.mem s ω → Ep_space_d κ s A → M.mem B X → M.MemberSubset B A → M.mem B D)
  critical_transitive : M.TransitiveSet κ
  support_transitive : M.TransitiveSet L
  lower_family : Em_source_d ω κ L X F
  upper_family : Em_source_d ω κ' L' Y F'
  lower_coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ L X F
  upper_coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' L' Y F'
  lower_atoms : Ea_atoms_d ω κ L F
  upper_atoms : Ea_atoms_d ω κ' L' F'
  lower_normal : En_source_d ω κ L X F
  upper_normal : En_source_d ω κ' L' Y F'
  upper_local : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω U' T' κ' L' F'
  upper_agreement : Ea_agree_d ω κ' Y U'
  upper_owner : ∃ K V, Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' K U' T' ∧ M.mem V U' ∧ FilterZF.Source_d U' K V

/-- 从同一原分解、终止原型及逐次施加数据构造所有替换模型和超幂箭头。
    组装的两条入腿都从原终止预鼠开始，节点间的竖边是构造出的移位图。 -/
theoremₛ Js_cover_replacement_run_d.closed_assemble_generated_l
    {ω α B H β m n G C E C' E' Original r U T U' T' u u' : M.Domain}
    (run : Js_cover_replacement_run_d (ZFC.models_zf_l ZC) ω α B H β m n G) (hw : M.IsOmega ω)
    (pairs : ∀ i l b a, M.SuccessorOf l i → Rd_entry_d i b G → Rd_entry_d l a G →
      M.mem a b ∧ ∃ p κ L F p' κ' L' F', Rd_entry_d b p E ∧ It_payload_d p κ L F ∧
        Rd_entry_d a κ C ∧ Rd_entry_d b p' E' ∧ It_payload_d p' κ' L' F' ∧
        Rd_entry_d a κ' C' ∧ Rd_entry_d κ κ' r ∧ Rd_entry_d L L' r ∧ Rd_entry_d F F' r)
    (lowerMoves : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E) (upperMoves : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E')
    (owner : M.TransitiveSet U) (mu : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) u U T) (mu' : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) u' U' T')
    (reflects : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω u u' U U' r) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω U T) (ωU : M.mem ω U)
    (closed : Sc_bounded_omega_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω U' T')
    (terminal : ∀ a, Rd_entry_d m a G → M.mem a B → ∃ p c X R d Y S χ,
      Rd_entry_d a p Original ∧ Js_replacement_generated_node_d (ZFC.models_zf_l ZC) ω p c X R d Y S χ)
    (inputs : ∀ i l b a p c X R d Y S χ t₀ t₁ κ κ' L L' F F',
      M.SuccessorOf l i → Rd_entry_d i b G → Rd_entry_d l a G →
      Js_replacement_generated_node_d (ZFC.models_zf_l ZC) ω p c X R d Y S χ →
      Rd_entry_d b t₀ E → It_payload_d t₀ κ L F → Rd_entry_d a κ C →
      Rd_entry_d b t₁ E' → It_payload_d t₁ κ' L' F' → Rd_entry_d a κ' C' →
      Js_replacement_closed_inputs_d ZC ω κ κ' L L' F F' X R Y S χ U' T' r) :
    ∃ N J J', Js_replacement_nodes_d (ZFC.models_zf_l ZC) ω n N ∧ Js_replacement_edges_d (ZFC.models_zf_l ZC) ω G C E C' E' N J J' r ∧
      ∃ a p c₀ d₀ X₀ Y₀ χ₀ base f₀ g₀ A z s,
        Rd_entry_d m a G ∧ M.mem a B ∧ Rd_entry_d a p Original ∧ Rd_entry_d m p N ∧
        Rd_triple_d p c₀ d₀ χ₀ ∧ Rd_triple_d base f₀ g₀ χ₀ ∧
        (∀ x y, Rd_entry_d x y f₀ ↔ M.mem x X₀ ∧ x = y) ∧
        (∀ x y, Rd_entry_d x y g₀ ↔ M.mem x Y₀ ∧ x = y) ∧
        (∀ x, ¬ M.mem x z) ∧ Rd_entry_d z β G ∧ Rd_entry_d z s A ∧
        M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) A n ∧ Js_replacement_suffix_d (ZFC.models_zf_l ZC) ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base z A := by
  obtain_dep ⟨a₀, ma, ahit⟩ := run.terminal
  obtain_dep ⟨p₀, c₀, X₀, R₀, d₀, Y₀, S₀, χ₀, original, seed⟩ := terminal a₀ ma ahit
  have build i l b a p c X R d Y S χ (successor : M.SuccessorOf l i)
      (ib : Rd_entry_d i b G) (la : Rd_entry_d l a G)
      (node : Js_replacement_generated_node_d (ZFC.models_zf_l ZC) ω p c X R d Y S χ) :
      ∃ q o P Rₚ o' P' Rₚ' k j j', Js_replacement_generated_node_d (ZFC.models_zf_l ZC) ω q o P Rₚ o' P' Rₚ' k ∧
        Js_replacement_generated_edge_d (ZFC.models_zf_l ZC) ω G C E C' E' r i l q p j j' := by
    obtain_dep ⟨_, t₀, κ, L, F, t₁, κ', L', F', lowerRow, lowerPayload, card,
      upperRow, upperPayload, card', _, _, _⟩ := pairs i l b a successor ib la
    have data := inputs i l b a p c X R d Y S χ t₀ t₁ κ κ' L L' F F' successor ib la node
      lowerRow lowerPayload card upperRow upperPayload card'
    obtain_dep ⟨K, K', src, dst⟩ := data.sources
    obtain_dep ⟨D, agreement, crit, tests⟩ := data.tests
    obtain_dep ⟨K₁, V, owner', hV, powers⟩ := data.upper_owner
    obtain ⟨tag, mx, my, base, _, _⟩ := node
    obtain_dep ⟨_, _, _, P, P', Rₚ, Rₚ', o, o', j, j', k, h, factor⟩ :=
      run.closed_reverse_step_l ZC pairs successor ib la lowerMoves upperMoves owner owner' mu mu'
        reflects theory ωU lowerRow lowerPayload upperRow upperPayload src dst mx my base agreement crit tests
        data.critical_transitive data.support_transitive data.lower_family data.upper_family
        data.lower_coherent data.upper_coherent data.lower_atoms data.upper_atoms data.lower_normal data.upper_normal
        data.upper_local closed data.upper_agreement hV powers
    obtain_dep ⟨v, hv⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))).total o' k
    obtain_dep ⟨q, hq⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))).total o v
    have nextTag : Rd_triple_d q o o' k := ⟨v, hv, hq⟩
    exact ⟨q, o, P, Rₚ, o', P', Rₚ', k, j, j',
      ⟨nextTag, factor.lower_code, factor.upper_code, factor.shift, factor.lower_source, factor.upper_source⟩,
      Js_replacement_generated_edge_d.make_l (ZFC.models_zf_l ZC) ib la lowerRow lowerPayload card upperRow upperPayload
        card' tag mx my nextTag factor⟩
  obtain_dep ⟨N, J, J', nodes, edges, last⟩ := run.generated_tables_l (ZFC.models_zf_l ZC) hw seed build
  refine ⟨N, J, J', nodes, edges, run.assemble_l (ZFC.models_zf_l ZC) hw nodes edges ?_⟩
  intro a row _
  have eq := run.graph.1.2 m a a₀ row ma
  subst a
  obtain ⟨tag, mx, my, base, _, _⟩ := seed
  exact ⟨p₀, c₀, X₀, R₀, d₀, Y₀, S₀, χ₀, original, last, tag, mx, my, base⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
