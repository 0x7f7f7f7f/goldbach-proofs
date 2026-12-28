import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism.CoverEarlyRootSkolemNameAtoms
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism.CoverEarlyRootSkolemNameWitness

/-! # 跨支撑 Skolem 代表的共同有限见证

只在具体存在指令上要求公式级见证匹配，由目标真值选出实际见证，回读较早
模型中的匹配代表、更新赋值并转移真值。共同有限支撑、四个拉回和原商射影
由既有 quotient 定理提供；这里不假定整张名字行等价或全初等性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在单一存在指令上，把目标侧实际见证回读为较早模型中的匹配代表。
    `witnessPull` 只量化满足该指令更新与真值的候选见证，不是整张名字行。 -/
theoremₛ js_early_skolem_formula_witness_pullback_l
    {ω κ ℓ X Y A B L P u₀ u₁ q q' π σ U U' c d R S e E E' ν F r o i s f g : M.Domain}
    (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c U R) (dst : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d U' S)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e U U') (transfer : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d U U' e)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω ν F) (instruction : Rd_entry_d r o F) (existsOp : Sop_d (kp_pair_l (ZF.modelsKP Z)) 3 o i s)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω U) (hE' : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E' ω U')
    (hf : M.mem f E) (hg : M.mem g E') (assign : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f g)
    (truth : Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' S E' F ν r g)
    (witnessPull : ∀ y g₁, M.mem y U' → Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g i y g₁ →
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' S E' F ν s g₁ →
      ∃ x, M.mem x U ∧ Rd_entry_d x y e ∧
        Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ x y) :
    ∃ x y f' g', M.mem x U ∧ M.mem y U' ∧ Rd_entry_d x y e ∧
      Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ x y ∧
      Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f i x f' ∧ Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g i y g' ∧ Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f' g' ∧
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) U R E F ν s f' ∧ Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' S E' F ν s g' := by
  obtain_dep ⟨H, eval⟩ := seval_exists_l (kp_pair_l (ZF.modelsKP Z)) Z U' S E' F program.2.1.1
  obtain_dep ⟨y, g₁, yU', update', trace'⟩ :=
    (ssat_exists_l (kp_pair_l (ZF.modelsKP Z)) Z program eval instruction existsOp hg).mp truth
  obtain_dep ⟨x, xU, xy, matched⟩ := witnessPull y g₁ yU' update' trace'
  obtain_dep ⟨iω, sr⟩ := (program.2.2 r o instruction).refs_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) existsOp
  have rn := (program.2.1.2.2 r).mpr ⟨o, instruction⟩
  have sn := program.2.1.1.transitive r rn s sr
  obtain_dep ⟨f', update, ff'⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ((hE f).mp hf) iω xU
  have gg' := update'.function_l (kp_pair_l (ZF.modelsKP Z)) ((hE' g).mp hg) iω yU'
  have inputs := assign.update_l (kp_pair_l (ZF.modelsKP Z)) bij.1.1.1 xy update update'
  have trace := (transfer.ssat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 src dst program sn hE hE'
    ((hE f').mpr ff') ((hE' g₁).mpr gg') inputs).mpr trace'
  exact ⟨x, y, f', g₁, xU, yU', xy, matched, update, update', inputs, trace, trace'⟩

/-- 共同有限商与实际存在见证的联合分支。

第一个合取项是原 quotient 定理的完整证书：真实共同支撑、两侧四个拉回、
约化幂射影及等号/隶属比较。第二项在实际存在指令上回读较早模型的见证，
更新两侧赋值并保留同一内部矩阵的真值。 -/
theoremₛ js_cover_early_root_joint_skolem_witness_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W q'
      A B α γ L P c₀ R₀ ρ u₀ u₁ H H'
      U U' cu cu' RU SU e E₀ E₁ ν Fₚ r₀ o i s f₀ g₀ : M.Domain}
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
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (og : M.IsOrdinal γ)
    (order : Ra_order_value_d A γ X L)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (uu : Rd_entry_d u₀ u₁ π)
    (left : Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H')
    (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu U RU) (dst : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu' U' SU)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e U U') (transfer : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cu cu' U U' e)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω ν Fₚ) (instruction : Rd_entry_d r₀ o Fₚ)
    (existsOp : Sop_d (kp_pair_l (ZF.modelsKP Z)) 3 o i s)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₀ ω U) (hE' : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₁ ω U')
    (hf : M.mem f₀ E₀) (hg : M.mem g₀ E₁) (assign : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₀ g₀)
    (truth : Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν r₀ g₀)
    (witnessPull : ∀ y g₁, M.mem y U' → Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i y g₁ →
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν s g₁ →
      ∃ x, M.mem x U ∧ Rd_entry_d x y e ∧
        Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ x y) :
    (∃ m n av bv av' bv' f g f' g',
      ∃ l v v' Q r t Uq Vq k h₀ k' h₀',
      M.mem l ω ∧ M.mem v J ∧ Rd_entry_d v v' σ ∧ Ei_d ω ℓ' v' ∧ Ep_space_d κ l Q ∧
      Fn0_d m l r ∧ Fn0_d n l t ∧ Fn0_d l ℓ v ∧ Fn0_d l ℓ' v' ∧
      Cp0_d m l ℓ r v av ∧ Cp0_d n l ℓ t v bv ∧
      Cp0_d m l ℓ' r v' av' ∧ Cp0_d n l ℓ' t v' bv' ∧
      Rd_entry_d v Uq F ∧ Rd_entry_d v' Vq F' ∧
      Ep_pull_d κ X m l r f k ∧ Ep_pull_d κ X n l t g h₀ ∧
      Ep_pull_d κ Y m l r f' k' ∧ Ep_pull_d κ Y n l t g' h₀' ∧
      (Rp_eq_d X Uq k h₀ ↔ Rp_eq_d Y Vq k' h₀') ∧
      (Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X Uq R k h₀ ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Y Vq S k' h₀') ∧
      ∃ G G' oq oq' pq pq' Cq Cq' Wq Wq' H₀ P₀ H₁ P₁,
        Rp_model_d (kp_pair_l (ZF.modelsKP Z)) Q X Uq R oq G pq Cq Wq ∧
        Rp_model_d (kp_pair_l (ZF.modelsKP Z)) Q Y Vq S oq' G' pq' Cq' Wq' ∧
        Rd_entry_d k H₀ pq ∧ Rd_entry_d h₀ P₀ pq ∧
        Rd_entry_d k' H₁ pq' ∧ Rd_entry_d h₀' P₁ pq' ∧
        (H₀ = P₀ ↔ H₁ = P₁) ∧ (Rd_entry_d H₀ P₀ Wq ↔ Rd_entry_d H₁ P₁ Wq')) ∧
    ∃ x y f₁ g₁,
      M.mem x U ∧ M.mem y U' ∧ Rd_entry_d x y e ∧
      Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ x y ∧
      Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f₀ i x f₁ ∧ Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i y g₁ ∧
      Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₁ g₁ ∧
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) U RU E₀ Fₚ ν s f₁ ∧ Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν s g₁ := by
  obtain_dep ⟨x, y, f₁, g₁, xU, yU', xy, right, update, update', inputs, trace, trace'⟩ :=
    js_early_skolem_formula_witness_pullback_l Z src dst bij transfer program instruction existsOp
      hE hE' hf hg assign truth witnessPull
  have matched := right
  obtain_dep ⟨m, hm, D, v, v', f, f', a, a', ia, ia',
      fv, ds, vv, aa, iaa, ff, ff', fc, rep, rep'⟩ := left
  obtain_dep ⟨n, hn, E, w, w', g, g', bval, bval', ja, ja',
      gw, es, ww, bb, jaa, gg, gg', gc, val, val'⟩ := right
  have move₁ := fc.value_l Z source target mx my root crit hm ds
  have move₂ := gc.value_l Z source target mx my root crit hn es
  have quotient := js_cover_early_root_skolem_reindex_quotient_l Z
    source mx my root owner owner' mn mn' map κfixed low agree agree'
    family family' system length fF
    (rep.index_l Z system limit) (val.index_l Z system limit)
    vv ww hm hn fv gw ds es oa hx og order sx projectum lt
    (root.1.1.input_mem_of_pairMember uu)
    (root.1.1.input_mem_of_pairMember aa)
    (root.1.1.input_mem_of_pairMember iaa)
    (root.1.1.input_mem_of_pairMember bb)
    (root.1.1.input_mem_of_pairMember jaa)
    ⟨ff.1, ff.2⟩ ⟨gg.1, gg.2⟩ ff'.1 gg'.1
    (fun ss x y hs sf xp => (move₁ ss x y hs xp).mp sf)
    (fun ss x y hs sg xp => (move₂ ss x y hs xp).mp sg)
  exact ⟨⟨m, n, v, w, v', w', f, g, f', g', quotient⟩,
    ⟨x, y, f₁, g₁, xU, yU', xy, matched, update, update', inputs, trace, trace'⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
