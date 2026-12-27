import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemCommonSupport.CoverEarlyRootSkolemReindexAtoms

/-! # 不同支撑上的实际共同商

从定向支撑表选择共同支撑，所属腿搬运该支撑、两个索引图和测度行。
对两侧共同有限幂的背景函数形成实际约化幂，并读取拉回代表的类。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 两份背景 Skolem 代表在共同支撑上的实际商原子。 -/
theoremₛ js_cover_early_root_skolem_reindex_quotient_l
    {ω κ K K₀ K₁ X R Y S N T N' T' c d b b' π σ m n D E
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ a₁ a₂ a₁' a₂'
      A α γ L c₀ R₀ ρ u₀ a i h j f g f' g' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T') (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (agree : Ea_agree_d ω κ X N) (agree' : Ea_agree_d ω κ Y N')
    (family : Em_source_d ω κ ℓ X F) (family' : Em_source_d ω κ ℓ' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀)
    (length : Rd_entry_d ℓ ℓ' σ) (fF : Rd_entry_d F F' σ)
    (a₁J : M.mem a₁ J) (a₂J : M.mem a₂ J) (a₁σ : Rd_entry_d a₁ a₁' σ) (a₂σ : Rd_entry_d a₂ a₂' σ)
    (hm : M.mem m ω) (hn : M.mem n ω)
    (ha₁ : Fn0_d m ℓ a₁) (ha₂ : Fn0_d n ℓ a₂)
    (ds : Ep_space_d κ m D) (es : Ep_space_d κ n E)
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (og : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (uX : M.mem u₀ X) (aX : M.mem a X) (iX : M.mem i X) (hX : M.mem h X) (jX : M.mem j X)
    (ff : Js_early_root_skolem_graph_d (ZF.modelsKP Z) D A X L u₀ a i f)
    (gg : Js_early_root_skolem_graph_d (ZF.modelsKP Z) E A X L u₀ h j g)
    (ff' : Fn0_d D Y f') (gg' : Fn0_d E Y g')
    (fm : ∀ s x y, M.mem s D → Rd_entry_d s x f → Rd_entry_d x y π → Rd_entry_d s y f')
    (gm : ∀ s x y, M.mem s E → Rd_entry_d s x g → Rd_entry_d x y π → Rd_entry_d s y g') :
    ∃ l v v' Q r t U V k h₀ k' h₀',
      M.mem l ω ∧ M.mem v J ∧ Rd_entry_d v v' σ ∧ Ei_d ω ℓ' v' ∧ Ep_space_d κ l Q ∧
      Fn0_d m l r ∧ Fn0_d n l t ∧ Fn0_d l ℓ v ∧ Fn0_d l ℓ' v' ∧
      Cp0_d m l ℓ r v a₁ ∧ Cp0_d n l ℓ t v a₂ ∧
      Cp0_d m l ℓ' r v' a₁' ∧ Cp0_d n l ℓ' t v' a₂' ∧
      Rd_entry_d v U F ∧ Rd_entry_d v' V F' ∧
      Ep_pull_d κ X m l r f k ∧ Ep_pull_d κ X n l t g h₀ ∧
      Ep_pull_d κ Y m l r f' k' ∧ Ep_pull_d κ Y n l t g' h₀' ∧
      (Rp_eq_d X U k h₀ ↔ Rp_eq_d Y V k' h₀') ∧ (Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R k h₀ ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Y V S k' h₀') ∧
      ∃ G G' o o' p p' C C' W W' H P H' P',
        Rp_model_d (kp_pair_l (ZF.modelsKP Z)) Q X U R o G p C W ∧ Rp_model_d (kp_pair_l (ZF.modelsKP Z)) Q Y V S o' G' p' C' W' ∧
        Rd_entry_d k H p ∧ Rd_entry_d h₀ P p ∧ Rd_entry_d k' H' p' ∧ Rd_entry_d h₀' P' p' ∧
        (H = P ↔ H' = P') ∧ (Rd_entry_d H P W ↔ Rd_entry_d H' P' W') := by
  obtain_dep ⟨v, hvJ, left, right⟩ := system.order.directed a₁ a₂ a₁J a₂J
  obtain_dep ⟨l, hl, hv, vinj⟩ := (system.indices v).mp hvJ
  obtain_dep ⟨_, _, r, m₀, l₀, _, _, rr, hv₀, ra⟩ := (system.order_spec a₁ v).mp left
  obtain_dep ⟨_, _, t, n₁, l₁, _, _, tt, hv₁, ta⟩ := (system.order_spec a₂ v).mp right
  have em := ra.1.domain_eq_l Z.1 ha₁
  have en := ta.1.domain_eq_l Z.1 ha₂
  have el₀ := hv₀.domain_eq_l Z.1 hv
  have el₁ := hv₁.domain_eq_l Z.1 hv
  subst m₀ n₁ l₀ l₁
  obtain_dep ⟨Q, _, qs⟩ := source.space_l Z hl
  have alg := owner.algebra_l (ZF.modelsKP Z)
  have vN := sc_finite_function_l (ZF.modelsKP Z) owner.omega owner.transitive alg.pair alg.union owner.omega_mem
    (owner.transitive ℓ (map.1.1.input_mem_of_pairMember length)) hl hv
  obtain_dep ⟨v', _, vσ⟩ := map.1.1.2.2 v vN
  have hvIndex := ec_support_image_l Z owner.omega owner.transitive owner'.transitive mn mn' map
    owner.omega_mem length vσ ⟨l, hl, hv, vinj⟩
  obtain_dep ⟨hv', ra'⟩ := ec_index_image_l Z owner.omega owner.transitive owner'.transitive mn mn' map
    owner.theory owner.omega_mem length a₁σ vσ hm hl rr hv ra
  obtain_dep ⟨_, ta'⟩ := ec_index_image_l Z owner.omega owner.transitive owner'.transitive mn mn' map
    owner.theory owner.omega_mem length a₂σ vσ hn hl tt hv ta
  obtain_dep ⟨U, vU⟩ := family.total l v hl hv
  have uN := (rd_entry_transitive_l owner.transitive (map.1.1.input_mem_of_pairMember fF) vU).2
  obtain_dep ⟨V, _, uV⟩ := map.1.1.2.2 U uN
  have vV := (map.entry_l Z owner.omega owner.transitive owner'.transitive mn mn' vσ uV fF).mp vU
  have ultra := family.at_l Z.1 vU hv qs
  have ultra' := family'.at_l Z.1 vV hv' qs
  obtain_dep ⟨k, h₀, k', h₀', kPull, hPull, kPull', hPull', eq, rel⟩ :=
    js_cover_early_root_skolem_reindex_atoms_l Z source mx my root owner owner' mn mn' map κfixed low agree agree'
      hm hn hl ds es qs rr tt fF vσ (family'.transfer_l agree') vU vV ultra ultra'
      oa hx og order sx projectum lt uX aX iX hX jX ff gg ff' gg' fm gm
  have kf := kPull.2.1.at_l Z.1 qs
  have hf := hPull.2.1.at_l Z.1 qs
  have kf' := kPull'.2.1.at_l Z.1 qs
  have hf' := hPull'.2.1.at_l Z.1 qs
  obtainₛ G, Gspec := ⟪Q ⟶ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ G', Gspec' := ⟪Q ⟶ Y⟫ using (kp_pair_l (ZF.modelsKP Z))
  have kG := (Gspec k).mpr (fn0_function_l (ZF.modelsKP Z) kf)
  have hG := (Gspec h₀).mpr (fn0_function_l (ZF.modelsKP Z) hf)
  have kG' := (Gspec' k').mpr (fn0_function_l (ZF.modelsKP Z) kf')
  have hG' := (Gspec' h₀').mpr (fn0_function_l (ZF.modelsKP Z) hf')
  obtain_dep ⟨o, p, C, W, model⟩ := rp_model_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ultra.base
    (fun v hv => fn0_of_function_l (ZF.modelsKP Z) ((Gspec v).mp hv)) ⟨k, kG⟩ R
  obtain_dep ⟨o', p', C', W', model'⟩ := rp_model_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ultra'.base
    (fun v hv => fn0_of_function_l (ZF.modelsKP Z) ((Gspec' v).mp hv)) ⟨k', kG'⟩ S
  obtain_dep ⟨H, _, kH⟩ := model.map.projection.2.2 k kG
  obtain_dep ⟨P, _, hP⟩ := model.map.projection.2.2 h₀ hG
  obtain_dep ⟨H', _, kH'⟩ := model'.map.projection.2.2 k' kG'
  obtain_dep ⟨P', _, hP'⟩ := model'.map.projection.2.2 h₀' hG'
  have eq₀ := rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ultra.base model.map kH hP
  have eq₁ := rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ultra'.base model'.map kH' hP'
  exact ⟨l, v, v', Q, r, t, U, V, k, h₀, k', h₀', hl, hvJ, vσ, hvIndex, qs, rr, tt, hv, hv', ra, ta, ra', ta',
    vU, vV, kPull, hPull, kPull', hPull', eq, rel, G, G', o, o', p, p', C, C', W, W', H, P, H', P',
    model, model', kH, hP, kH', hP', eq₀.trans (eq.trans eq₁.symm),
    (model.relation k h₀ H P kH hP).trans (rel.trans (model'.relation k' h₀' H' P' kH' hP').symm)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
