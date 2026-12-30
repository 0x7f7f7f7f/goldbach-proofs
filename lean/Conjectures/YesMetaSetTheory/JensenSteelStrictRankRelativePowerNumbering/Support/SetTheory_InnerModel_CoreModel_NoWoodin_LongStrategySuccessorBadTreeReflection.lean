import YesMetaZFC.SetTheory.Collapse.RelationSequence
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_cover_successor_terminal_desc_pullback_l
    {ω H S h V T u X R c c₀ π f f₀ : M.Domain}
    (hω : M.IsOmega ω) (hH : M.TransitiveSet H) (hV : M.TransitiveSet V)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) h H S) (mu : Smem_d (kp_pair_l (ZF.modelsKP Z)) u V T) (mc : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω h u H V π)
    (hcc₀ : Rd_entry_d c₀ c π)
    (hωH : M.mem ω H) (hff₀ : Rd_entry_d f₀ f π)
    (hf : Fn0_d ω X f) (hd : Wf_desc_d R f) :
    ∃ X₀ R₀,
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c₀ X₀ R₀ ∧ M.mem X₀ H ∧ M.mem R₀ H ∧
      Rd_entry_d X₀ X π ∧ Rd_entry_d R₀ R π ∧
      Fn0_d ω X₀ f₀ ∧ Wf_desc_d R₀ f₀ := by
  obtain_dep ⟨X₀, R₀, mc₀, hXX₀, hRR₀⟩ :=
    ep_set_model_pull_l Z hω hH hV mh mu map hcc₀ mc
  have hωω : Rd_entry_d ω ω π := map.omega_l (kp_pair_l (ZF.modelsKP Z)) Z hω hH hV mh mu hωH
  have hωπ : ∀ i, M.mem i ω → Rd_entry_d i i π :=
    map.natural_l Z hω hH hV mh mu hωH
  have hc₀H := map.1.1.input_mem_of_pairMember hcc₀
  have hX₀H : M.mem X₀ H := (mc₀.1.mem_l M hH hc₀H).1
  have hR₀H : M.mem R₀ H := (mc₀.1.mem_l M hH hc₀H).2
  have hf₀H := map.1.1.input_mem_of_pairMember hff₀
  have hf₀ : Fn0_d ω X₀ f₀ :=
    (map.function_l Z hω hH hV mh mu hωω hXX₀ hff₀).mpr hf
  refine ⟨X₀, R₀, mc₀, hX₀H, hR₀H, hXX₀, hRR₀, hf₀, ?_⟩
  intro i j x₀ y₀ hij hix₀ hjy₀
  have hx₀H : M.mem x₀ H := (rd_entry_transitive_l hH hf₀H hix₀).2
  have hy₀H : M.mem y₀ H := (rd_entry_transitive_l hH hf₀H hjy₀).2
  obtain_dep ⟨x, _, hx⟩ := map.1.1.2.2 x₀ hx₀H
  obtain_dep ⟨y, _, hy⟩ := map.1.1.2.2 y₀ hy₀H
  have hii : Rd_entry_d i i π := hωπ i (hf₀.bound_l hix₀).1
  have hjj : Rd_entry_d j j π := hωπ j (hf₀.bound_l hjy₀).1
  have hix : Rd_entry_d i x f :=
    (map.entry_l Z hω hH hV mh mu hii hx hff₀).mp hix₀
  have hjy : Rd_entry_d j y f :=
    (map.entry_l Z hω hH hV mh mu hjj hy hff₀).mp hjy₀
  exact (map.entry_l Z hω hH hV mh mu hy hx hRR₀).mpr
    (hd i j x y hij hix hjy)

theoremₛ js_cover_long_strategy_successor_bad_tree_reflection_l
    {ω H S h V T u X R c c₀ π f f₀ : M.Domain}
    (hω : M.IsOmega ω) (hH : M.TransitiveSet H) (hV : M.TransitiveSet V)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) h H S) (mu : Smem_d (kp_pair_l (ZF.modelsKP Z)) u V T) (mc : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω h u H V π)
    (hcc₀ : Rd_entry_d c₀ c π)
    (hωH : M.mem ω H) (hff₀ : Rd_entry_d f₀ f π)
    (hf : Fn0_d ω X f) (hd : Wf_desc_d R f) :
    ∃ X₀ R₀,
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c₀ X₀ R₀ ∧
      Rd_entry_d X₀ X π ∧ Rd_entry_d R₀ R π ∧ ¬ Wf_rel_d X₀ R₀ := by
  obtain_dep ⟨X₀, R₀, mc₀, _, _, hXX₀, hRR₀, hf₀, hd₀⟩ :=
    js_cover_successor_terminal_desc_pullback_l Z hω hH hV mh mu mc map
      hcc₀ hωH hff₀ hf hd
  refine ⟨X₀, R₀, mc₀, hXX₀, hRR₀, ?_⟩
  intro hw
  exact wf_no_desc_l Z hω hw hf₀ hd₀

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
