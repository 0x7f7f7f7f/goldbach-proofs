import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementDecomposition.CoverReplacementPairs
import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementReverseFactor.CoverReplacementFactor
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # 沿替换链反向施加实际扩张子

从链中的 b → a 读出 b 处的两张原载荷，在 a 处的两侧替换模型上施加。
移位的源映射将原共同段上的一致性传到临界坐标与有限幂测试。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 反向的一步由同一条有限分解边确定。所得上方商保留完整呈示。
    该商一旦良基，两侧实际超幂、移位与同一复合图均由其数据构造。 -/
theoremₛ Js_cover_replacement_run_d.reverse_step_l
    {ω α B H β m n G C E C' E' i l b a p₀ p₁
      κ κ' L L' F F' K K' X R Y S c d χ U T U' T' u u' r D : M.Domain}
    (run : Js_cover_replacement_run_d Z ω α B H β m n G)
    (pairs : ∀ s t b a, M.SuccessorOf t s → Rd_entry_d s b G → Rd_entry_d t a G →
      M.mem a b ∧ ∃ p γ J A p' γ' J' A',
        Rd_entry_d b p E ∧ It_payload_d p γ J A ∧ Rd_entry_d a γ C ∧
        Rd_entry_d b p' E' ∧ It_payload_d p' γ' J' A' ∧ Rd_entry_d a γ' C' ∧
        Rd_entry_d γ γ' r ∧ Rd_entry_d J J' r ∧ Rd_entry_d A A' r)
    (successor : M.SuccessorOf l i) (current : Rd_entry_d i b G) (next : Rd_entry_d l a G)
    (lowerMoves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E) (upperMoves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E')
    (owner : M.TransitiveSet U) (owner' : M.TransitiveSet U')
    (mu : Smem_d (kp_pair_l (ZF.modelsKP Z)) u U T) (mu' : Smem_d (kp_pair_l (ZF.modelsKP Z)) u' U' T') (reflects : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω u u' U U' r)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω U T) (ωU : M.mem ω U)
    (lowerRow : Rd_entry_d b p₀ E) (lowerPayload : It_payload_d p₀ κ L F)
    (upperRow : Rd_entry_d b p₁ E') (upperPayload : It_payload_d p₁ κ' L' F')
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ' K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (base : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y χ)
    (sectionAgreement : ∀ x y, M.mem x D → (Rd_entry_d x y χ ↔ Rd_entry_d x y r))
    (critSection : M.mem κ D)
    (tests : ∀ s A B, M.mem s ω → Ep_space_d κ s A → M.mem B X → M.MemberSubset B A → M.mem B D)
    (κt : M.TransitiveSet κ) (Lt : M.TransitiveSet L)
    (family : Em_source_d ω κ L X F) (family' : Em_source_d ω κ' L' Y F')
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F) (coherent' : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ' L' Y F')
    (atoms : Ea_atoms_d ω κ L F) (atoms' : Ea_atoms_d ω κ' L' F')
    (normal : En_source_d ω κ L X F) (normal' : En_source_d ω κ' L' Y F') :
    M.mem a α ∧ M.mem a b ∧ Rd_entry_d a κ C ∧ Rd_entry_d a κ' C' ∧
    ∃ J O A D₀ s T₀ V q e Q W,
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ' L' Y S F' J O A D₀ s T₀ V ∧ Di_limit_d D₀ s T₀ V q Q W ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) e Q W ∧
      (Wf_rel_d Q W → ∃ P P' Rₚ Rₚ' o o' j j' k h, Js_cover_replacement_factor_d Z
        ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h) := by
  obtain_dep ⟨decrease, p, κ₀, L₀, F₀, p', κ₁, L₁, F₁,
    lo, payload, card, up, payload', card', κr, Lr, Fr⟩ := pairs i l b a successor current next
  have idLow := lowerMoves.2 b p p₀ lo lowerRow
  have idUp := upperMoves.2 b p' p₁ up upperRow
  subst p p'
  obtain ⟨sameκ, sameL, sameF⟩ := payload.unique_l lowerPayload
  obtain ⟨sameκ', sameL', sameF'⟩ := payload'.unique_l upperPayload
  subst κ₀ L₀ F₀ κ₁ L₁ F₁
  have hκ := (sectionAgreement κ κ' critSection).mpr κr
  have maps : Ea_maps_d ω κ X χ r := fun s A B D₁ hs hA hBX hBA read =>
    (sectionAgreement B D₁ (tests s A B hs hA hBX hBA)).mp read
  obtain_dep ⟨J, O, A, D₀, s, T₀, V₀, q, e, Q, W, system, limit, model, _⟩ :=
    ep_ultrapower_l Z source family coherent
  obtain_dep ⟨J', O', A', D₀', s', T₀', V₀', q', e', Q', W', system', limit', model', _⟩ :=
    ep_ultrapower_l Z target family' coherent'
  have raw := ep_copy_l Z source target mx my base hκ owner owner' mu mu' reflects theory ωU Lr Fr
    family family' coherent coherent' maps system limit model system' limit' model'
  exact ⟨run.graph.output_mem_of_pairMember next, decrease, card, card',
    J', O', A', D₀', s', T₀', V₀', q', e', Q', W', system', limit', model',
    fun wf => js_cover_replacement_collapse_l Z source target mx my base hκ owner owner' mu mu' reflects
      ωU Lr Fr κt Lt family family' coherent coherent' atoms atoms' normal normal'
      system limit model system' limit' model' raw wf⟩

/-- 在已有的两条实际合成路线之后接一次替换。新方块仍由同一复合图见证。 -/
theoremₛ Js_cover_replacement_factor_d.append_l
    {ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h
      c₀ d₀ X₀ Y₀ χ₀ f g old : M.Domain}
    (step : Js_cover_replacement_factor_d Z ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h)
    (lower : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ c X₀ X f) (upper : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d₀ d Y₀ Y g)
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ d₀ X₀ Y₀ χ₀)
    (lowerPath : It_comp_d f χ old) (upperPath : It_comp_d χ₀ g old) :
    ∃ f' g' new, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ o X₀ P f' ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d₀ o' Y₀ P' g' ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ o' X₀ P' new ∧ It_comp_d f j f' ∧ It_comp_d g j' g' ∧
      It_comp_d f' k new ∧ It_comp_d χ₀ g' new := by
  obtain_dep ⟨f', low, lowLaw⟩ := it_comp_elementary_l Z lower step.lower_map
  obtain_dep ⟨g', high, highLaw⟩ := it_comp_elementary_l Z upper step.upper_map
  obtain_dep ⟨new, both, bothLaw⟩ := it_comp_elementary_l Z lower step.composite
  obtain_dep ⟨v, _, topLaw⟩ := it_comp_elementary_l Z root high
  have left := lowLaw.assoc_l step.lower_square bothLaw
  have viaOld := lowerPath.assoc_l step.upper_square bothLaw
  have viaTop := upperPath.assoc_l highLaw topLaw
  have eq := viaTop.unique_l Z.1 viaOld
  exact ⟨f', g', new, low, high, both, lowLaw, highLaw, left, eq ▸ topLaw⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
