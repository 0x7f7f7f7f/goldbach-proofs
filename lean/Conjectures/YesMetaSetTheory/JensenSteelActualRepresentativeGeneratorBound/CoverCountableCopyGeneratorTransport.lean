import Conjectures.YesMetaSetTheory.StackingFullSupportGenerators.ExtenderGenerators
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CopySuccessor

/-! # §5.22 像内生成元反射

沿活动后继的同一次复制方块搬运产生序数的单坐标见证。
结论适用于因子图像内的生成元。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}}

section General

variable (Z : M.Models ZF)

theoremₛ js_generator_image_reflection_l
    {ω κ κ' ell ell' X R Y S O O' V V' P P' Rₚ Rₚ'
      c c' b b' q q' σ π j j' k η η' : M.Domain}
    (hω : M.IsOmega ω)
    (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (hO : M.TransitiveSet O)
    (hP : M.TransitiveSet P) (hP' : M.TransitiveSet P')
    (mSource : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (mTarget : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' Y S)
    (mOwner : Smem_d (kp_pair_l (ZF.modelsKP Z)) b O V) (mOwner' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' O' V')
    (mdl : Smem_d (kp_pair_l (ZF.modelsKP Z)) q P Rₚ) (mdl' : Smem_d (kp_pair_l (ZF.modelsKP Z)) q' P' Rₚ')
    (hπ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c' X Y π)
    (hj' : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c' q' Y P' j')
    (hk : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω q q' P P' k)
    (hσ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' O O' σ)
    (hκπ : Rd_entry_d κ κ' π)
    (hκσ : Rd_entry_d κ κ' σ)
    (hLσ : Rd_entry_d ell ell' σ)
    (hLk : Rd_entry_d ell ell' k)
    (hκ : M.IsOrdinal κ) (hell : M.IsOrdinal ell)
    (commute : ∀ x x' y y', Rd_entry_d x x' π → Rd_entry_d x y j →
      Rd_entry_d x' y' j' → Rd_entry_d y y' k)
    (fixed : ∀ a a', M.mem a ell → Rd_entry_d a a' σ → Rd_entry_d a a' k)
    (hηη' : Rd_entry_d η η' k)
    (gen' : Je_generator_d κ' Y ell' j' η') :
    Je_generator_d κ X ell j η ∧ Rd_entry_d η η' σ := by
  have hηP : M.mem η P := hk.1.1.input_mem_of_pairMember hηη'
  have hηell : M.mem η ell :=
    (hk.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mdl mdl' hηη' hLk).mpr gen'.1
  have hellO : M.mem ell O := hσ.1.1.input_mem_of_pairMember hLσ
  have hηO : M.mem η O := hO ell hellO η hηell
  obtain_dep ⟨ζ, _, hηζ⟩ := hσ.1.1.2.2 η hηO
  have hkηζ : Rd_entry_d η ζ k := fixed η ζ hηell hηζ
  have hζη' : ζ = η' := hk.1.1.1.2 η ζ η' hkηζ hηη'
  have hηη'σ : Rd_entry_d η η' σ := hζη' ▸ hηζ
  have hη := hell.mem hηell
  have habove : η = κ ∨ M.mem κ η := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) hκ hη with same | below | above
    · exact Or.inl same.symm
    · exact Or.inr below
    · have hη'κ' := (hσ.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mOwner mOwner' hηη'σ hκσ).mp above
      rcases gen'.2.1 with same | critical
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) η' (same.symm ▸ hη'κ')).elim
      · have hell' := hk.ordinal_l Z hω hP hP' mdl mdl' hLk hell
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) η' ((hell'.mem gen'.1).transitive κ' critical η' hη'κ')).elim
  refine ⟨⟨hηell, habove, ?_⟩, hηη'σ⟩
  intro values
  obtain_dep ⟨ξ, ξη, f, fX, ff, g, fg, gξη⟩ := values
  have hξP : M.mem ξ P := hP η hηP ξ ξη
  obtain_dep ⟨f', hf'Y, hπff'⟩ := hπ.1.1.2.2 f fX
  have hff' : Fn0_d κ' κ' f' :=
    (hπ.function_l Z hω hX hY mSource mTarget hκπ hκπ hπff').mp ff
  obtain_dep ⟨g', _, hf'g'⟩ := hj'.1.1.2.2 f' hf'Y
  have hgg' : Rd_entry_d g g' k := commute f f' g g' hπff' fg hf'g'
  obtain_dep ⟨ξ', _, hξξ'⟩ := hk.1.1.2.2 ξ hξP
  have hξ'η' := (hk.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω mdl mdl' hξξ' hηη').mp ξη
  have hg'hit : Rd_entry_d ξ' η' g' :=
    (hk.entry_l Z hω hP hP' mdl mdl' hξξ' hηη' hgg').mp gξη
  exact gen'.2.2 ⟨ξ', hξ'η', f', hf'Y, hff', g', hf'g', hg'hit⟩

end General

section Successor

variable (ZC : M.Models ZFC)

theoremₛ js_ep_copy_successor_generator_read_l
    {ω κ κ' K K' K₀ K₁ L L' X R Y S N R₀ N' R₁ c d b b' π σ F F' P Rₚ o j₀ V₀ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' K' Y S)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K₀ N R₀) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' K₁ N' R₁)
    (agree : Ea_agree_d ω κ X N) (agree' : Ea_agree_d ω κ' Y N')
    (inside : M.MemberSubset N' Y)
    (branches : Sc_branch_d ω Y) (hierarchy : Sc_hierarchy_d Y)
    (power : Sc_power_d Y) (cover : Sc_cover_d Y)
    (small : Sh_source_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω Y)
    (ob : Sc_branch_d ω N') (op : Sc_power_d N') (oc : Sc_cover_d N')
    (hm : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (hn : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d Y S)
    (hπ : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c d X Y π) (hκπ : Rd_entry_d κ κ' π)
    (h₀ : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b N R₀) (h₁ : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b' N' R₁)
    (hσ : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω b b' N N' σ)
    (hκσ : Rd_entry_d κ κ' σ) (hLσ : Rd_entry_d L L' σ) (hFσ : Rd_entry_d F F' σ)
    (maps : Ea_maps_d ω κ X π σ)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω N R₀ κ L F)
    (hlim : M.IsLimitOrdinal L) (level : Er_level_d N L V₀)
    (mdl : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) o P Rₚ)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ L F c o j₀)
    (hκ : M.IsOrdinal κ) :
    ∃ P' Rₚ' o' j' k,
      Ep_successor_d (ZFC.models_zf_l ZC) ω κ' L' Y S F' P' Rₚ' ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) o' P' Rₚ' ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' L' F' d o' j' ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω o o' P P' k ∧
      (∀ η η', Rd_entry_d η η' k → Je_generator_d κ' Y L' j' η' →
        Je_generator_d κ X L j₀ η ∧ Rd_entry_d η η' σ) := by
  obtain_dep ⟨P', Rₚ', o', j', k, successor, mdl', ultra', hk, _, _, fixed,
      support, _, commute, _, _, _, _, _, _, _, _, _, _, lowerSource, upperSource⟩ :=
    ep_copy_successor_l ZC source target owner owner' agree agree' inside branches hierarchy power
      cover small ob op oc hm hn hπ hκπ h₀ h₁ hσ hκσ hLσ hFσ maps loc hlim level mdl ultra
  obtain_dep ⟨_, pSource⟩ := lowerSource
  obtain_dep ⟨_, pTarget⟩ := upperSource
  have copiedUltrapower := ultra'
  obtain_dep ⟨X₀, R₀, Y₀, S₁, _, _, _, _, _, _, _, _, _, _, _, _, _,
      sourceCode, targetCode, _, _, _, _, _, _, _, _, hj', _⟩ := ultra'
  obtain_dep ⟨ex, er⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) sourceCode.1 hn.1
  obtain_dep ⟨ey, es⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) targetCode.1 mdl'.1
  subst X₀ R₀ Y₀ S₁
  exact ⟨P', Rₚ', o', j', k, successor, mdl', copiedUltrapower, hk,
    fun _ _ image gen => js_generator_image_reflection_l (ZFC.models_zf_l ZC) source.omega
      source.transitive target.transitive owner.transitive pSource.transitive pTarget.transitive
      hm hn h₀ h₁ mdl mdl' hπ hj' hk hσ hκπ hκσ hLσ support hκ hlim.1
      commute fixed image gen⟩

end Successor

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
