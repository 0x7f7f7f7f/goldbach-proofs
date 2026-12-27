import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism.CoverEarlyRootSkolemNames

/-! # 复制名字在同一对规范极限上的原子关系

每对名字带有实际函数限制和两侧商值。由限制方程读出逐点交换，
再用共同支撑上的测度比较消去名字和支撑的选择。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 跨支撑比较保证复制名字关系双向保持实际等号和隶属。 -/
theoremₛ js_early_skolem_match_atoms_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α γ L P c₀ R₀ ρ u₀ u₁ H E H' E' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T') (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (agree : Ea_agree_d ω κ X N) (agree' : Ea_agree_d ω κ Y N')
    (length : Rd_entry_d ℓ ℓ' σ) (fF : Rd_entry_d F F' σ)
    (family : Em_source_d ω κ ℓ X F) (family' : Em_source_d ω κ ℓ' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀) (limit : Di_limit_d A₀ p₀ T₀ S₀ q C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ' Y S F' J' O' Z₀' A₀' p₀' T₀' S₀') (limit' : Di_limit_d A₀' p₀' T₀' S₀' q' C' W')
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (uu : Rd_entry_d u₀ u₁ π)
    (left : Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H')
    (right : Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ E E') :
    (H = E ↔ H' = E') ∧ (Rd_entry_d H E W ↔ Rd_entry_d H' E' W') := by
  obtain_dep ⟨m, hm, D, v, v', f, f', a, a', i, i', fv, ds, vv, aa, ii, ff, ff', fc, rep, rep'⟩ := left
  obtain_dep ⟨n, hn, E, w, w', g, g', h, h', j, j', fw, es, ww, hh, jj, gg, gg', gc, val, val'⟩ := right
  have move₁ := fc.value_l Z source target mx my root crit hm ds
  have move₂ := gc.value_l Z source target mx my root crit hn es
  exact js_cover_early_root_skolem_reindex_values_l Z source target mx my root owner owner' mn mn' map κfixed low agree agree'
    family family' system limit system' limit' length fF vv ww hm hn fv fw ds es
    oa hx og hl sx projectum lt
    (root.1.1.input_mem_of_pairMember uu) (root.1.1.input_mem_of_pairMember aa)
    (root.1.1.input_mem_of_pairMember ii) (root.1.1.input_mem_of_pairMember hh)
    (root.1.1.input_mem_of_pairMember jj)
    ⟨ff.1, ff.2⟩ ⟨gg.1, gg.2⟩ ff'.1 gg'.1
    (fun s x y hs sf xy => (move₁ s x y hs xy).mp sf)
    (fun s x y hs sg xy => (move₂ s x y hs xy).mp sg)
    rep val rep' val'

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
