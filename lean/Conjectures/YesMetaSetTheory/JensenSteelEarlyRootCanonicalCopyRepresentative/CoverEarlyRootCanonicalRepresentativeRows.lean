import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootCanonicalCopyRepresentative.CoverEarlyRootExistentialNameProducer

/-! # 规范 Skolem 代表确实表示公式指令的中间见证

这里固定一条较早模型中的真实 Skolem 选择行。目标侧规范图与原复制图必须
同时满足同一原行的复制关系；中间见证另有一份原复制代表。两条目标复制图
在同一个有限支撑上重新读取，联合有限商证明它们的商值相同。因此结论锁定
的是原复制图，而不是任意与目标商值等价的函数代表。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一原 Skolem 行的规范复制与见证复制在有限共同商中具有同一商值。

`g` 是待认证的目标规范图，`h` 是已经表示中间见证 `y` 的原复制图。先为
`g` 任取一个实际商代表，再把 `g` 与 `h` 送入跨支撑值定理。两侧原商值都
是 `x`，故规范图的实际商值必等于 `y`。证明没有使用任意等价代表。 -/
theoremₛ js_early_skolem_match_of_canonical_rows_l
    {ω κ κ' K K' K₀ K₁ X R Y S N T N' T' c d b b' π σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W
      J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α γ L P c₀ R₀ ρ u₀ u₁
      m D v f a i a' i' v' g h x y : M.Domain}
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
    (og : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (uu : Rd_entry_d u₀ u₁ π)
    (hm : M.mem m ω) (hv : Fn0_d m ℓ v) (ds : Ep_space_d κ m D)
    (aX : M.mem a X) (iX : M.mem i X)
    (ff : Js_early_skolem_graph_d (ZF.modelsKP Z) D A X L u₀ a i f)
    (rep : Ep_repr_d q v f x)
    (vv : Rd_entry_d v v' σ) (aa : Rd_entry_d a a' π) (ii : Rd_entry_d i i' π)
    (gg : Js_early_skolem_graph_d (ZF.modelsKP Z) D B Y P u₁ a' i' g)
    (fg : Js_early_root_rep_d π D Y f g)
    (hh : Js_early_skolem_graph_d (ZF.modelsKP Z) D B Y P u₁ a' i' h)
    (fh : Js_early_root_rep_d π D Y f h)
    (repH : Ep_repr_d q' v' h y) :
    Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ x y := by
  have uX := root.1.1.input_mem_of_pairMember uu
  have mm := map.natural_l Z owner.omega owner.transitive owner'.transitive
    mn mn' owner.omega_mem m hm
  have hv' := (map.function_l Z owner.omega owner.transitive owner'.transitive
    mn mn' mm length vv).mp hv
  have vJ := rep.index_l Z system limit
  obtain_dep ⟨_, _, _, vinj⟩ := (system.indices v).mp vJ
  have v'J := (system'.indices v').mpr (ec_support_image_l Z owner.omega owner.transitive
    owner'.transitive mn mn' map owner.omega_mem length vv ⟨m, hm, hv, vinj⟩)
  obtain_dep ⟨gY, gfun, _, _, _⟩ := fg.read_l Z target.transitive
  obtain_dep ⟨z, _, repG⟩ := ep_repr_exists_l Z family' system' limit' v'J hv' ds gY gfun
  have atoms := js_cover_early_root_skolem_reindex_values_l Z
    source target mx my root owner owner' mn mn' map κfixed low agree agree'
    family family' system limit system' limit' length fF
    vv vv hm hm hv hv ds ds oa hx og order sx projectum lt
    uX aX iX aX iX
    ⟨ff.1, ff.2⟩ ⟨ff.1, ff.2⟩ gfun hh.1
    (fun s x y hs sf xp =>
      (fg.value_l Z source target mx my root crit hm ds s x y hs xp).mp sf)
    (fun s x y hs sf xp =>
      (fh.value_l Z source target mx my root crit hm ds s x y hs xp).mp sf)
    rep rep repG repH
  have hzy : z = y := atoms.1.mp rfl
  exact ⟨m, hm, D, v, v', f, g, a, a', i, i',
    hv, ds, vv, aa, ii, ff, gg, fg, rep, hzy ▸ repG⟩

/-- 真实选择行给出的公式级规范代表实例，并直接消费联合有限商定理。

`choiceRows` 只提供原 Skolem 行、它的规范原复制 `g`、已经表示中间见证的
原复制 `h`，以及有限同支撑证书。它不提供 `g` 表示 `y` 的结论，也不允许
用任意与 `y` 等价的代表替换 `h`。内部定理先证明这一规范代表结论，再把
得到的匹配名字送入既有联合见证定理。 -/
theoremₛ js_cover_early_root_joint_skolem_witness_of_canonical_rows_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W q'
      J' O' Z₀' A₀' p₀' T₀' S₀' C' W'
      A B α β γ δ L P c₀ d₀ R₀ S₁ ρ u₀ u₁ H H'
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
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ' Y S F' J' O' Z₀' A₀' p₀' T₀' S₀')
    (limit' : Di_limit_d A₀' p₀' T₀' S₀' q' C' W')
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ)
    (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (order : Ra_order_value_d A γ X L)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d₀ Y B S₁)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d₀ S₁ π sx.1 sy.1)
    (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (uu : Rd_entry_d u₀ u₁ π)
    (left : Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H')
    (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu U RU) (dst : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu' U' SU)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e U U') (transfer : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cu cu' U U' e)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω ν Fₚ) (instruction : Rd_entry_d r₀ o Fₚ)
    (existsOp : Sop_d (kp_pair_l (ZF.modelsKP Z)) 3 o i s)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₀ ω U) (hE' : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₁ ω U')
    (hf : M.mem f₀ E₀) (hg : M.mem g₀ E₁) (assign : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₀ g₀)
    (truth : Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν r₀ g₀)
    (choiceRows : ∀ y g₁, M.mem y U' → Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i y g₁ →
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν s g₁ →
      ∃ x m D v f a si a' si' v' g h,
        M.mem x U ∧ Rd_entry_d x y e ∧
        M.mem m ω ∧ Fn0_d m ℓ v ∧ Ep_space_d κ m D ∧
        M.mem a X ∧ M.mem si X ∧
        Js_early_skolem_graph_d (ZF.modelsKP Z) D A X L u₀ a si f ∧
        Ep_repr_d q v f x ∧
        Rd_entry_d v v' σ ∧ Rd_entry_d a a' π ∧ Rd_entry_d si si' π ∧
        Js_early_skolem_graph_d (ZF.modelsKP Z) D B Y P u₁ a' si' g ∧
        Js_early_root_rep_d π D Y f g ∧
        Js_early_skolem_graph_d (ZF.modelsKP Z) D B Y P u₁ a' si' h ∧
        Js_early_root_rep_d π D Y f h ∧
        Ep_repr_d q' v' h y) :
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
      Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f₀ i x f₁ ∧ Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i y g₁ ∧ Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₁ g₁ ∧
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) U RU E₀ Fₚ ν s f₁ ∧ Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν s g₁ := by
  apply js_cover_early_root_joint_skolem_witness_l Z
    source target mx my root crit owner owner' mn mn' map κfixed low agree agree'
    length fF family family' system limit oa hx og order sx projectum lt uu left
    src dst bij transfer program instruction existsOp hE hE' hf hg assign truth
  intro y g₁ yU' update' trace'
  obtain_dep ⟨x, m, D, v, f, a, si, a', si', v', g, h,
      xU, xy, hm, hv, ds, aX, siX, ff, rep, vv, aa, ssi, gg, fg, hh, fh, repH⟩ :=
    choiceRows y g₁ yU' update' trace'
  have matched := js_early_skolem_match_of_canonical_rows_l Z
    source target mx my root crit owner owner' mn mn' map κfixed low agree agree'
    length fF family family' system limit system' limit'
    oa hx og order sx projectum lt uu
    hm hv ds aX siX ff rep vv aa ssi gg fg hh fh repH
  exact ⟨x, xU, xy, matched⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
