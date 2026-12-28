import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootCanonicalCopyRepresentative.CoverEarlyRootJointSkolemWitness
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism.CoverEarlyRootSkolemNames

/-! # 从有限原支撑产生存在见证的匹配名字

这里只读取一个实际目标商值所在的有限原支撑，以及该支撑所有规范复制的
目标代表码。复制沿用已有的根代表和商代表定理；随后用同一商中的恒等
拉回辨认实际目标值。最后把这一局部生产者送入联合 Skolem 见证定理的
`witnessPull` 参数。整个论证不假定名字行等价、整模型初等性或
`witnessPull` 本身。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 一个实际商值的有限原支撑，以及该支撑的每个规范复制在实际目标商中的
    代表码。`value` 保留较早模型中的原名字；`copies` 只陈述复制后的实际
    代表值，不陈述整张名字行或任意模型元素上的等价关系。 -/
structure Js_early_skolem_value_copy_d
    (k : M.Models KP)
    (ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H y : M.Domain) : Prop where
  value : Js_early_skolem_value_d k ω κ ℓ X A L u₀ q H
  copies : ∀ n D v f a i a' i' v' g,
    M.mem n ω → Fn0_d n ℓ v → Ep_space_d κ n D →
    Js_early_skolem_graph_d k D A X L u₀ a i f → Ep_repr_d q v f H →
    Rd_entry_d a a' π → Rd_entry_d i i' π → Rd_entry_d v v' σ →
    Js_early_skolem_graph_d k D B Y P u₁ a' i' g →
    Js_early_root_rep_d π D Y f g → Ep_repr_d q' v' g y

/-- 有限原支撑的规范复制产生实际目标值的匹配名字。

先调用已有的单值复制定理得到目标商名字，再从其代表码读取实际目标值。
同一支撑上的恒等拉回给出两个商值的等号，因此把复制的名字回写到实际
目标值上。这里没有使用整张名字行，也没有使用全初等性。 -/
theoremₛ js_early_skolem_match_of_value_copy_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α β γ δ L P c₀ d₀ R₀ S₁ u₀ u₁ H y : M.Domain}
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
    (copy : Js_early_skolem_value_copy_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H y) :
    Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H y := by
  obtain_dep ⟨H', _, matched⟩ :=
    js_early_skolem_match_exists_l Z source target mx my root crit
      owner owner' mn mn' map length family family' system limit system' limit'
      oa hx ob hy og hl od hp sx sy skolem uu copy.value
  have originalMatch := matched
  obtain_dep ⟨n, hn, D, v, v', f, g, a, a', i, i', fv, space, vv, aa, ii,
      ff, gg, fg, rep, rep'⟩ := matched
  have targetRep : Ep_repr_d q' v' g y :=
    copy.copies n D v f a i a' i' v' g hn fv space ff rep aa ii vv gg fg
  have nn := map.natural_l Z owner.omega owner.transitive owner'.transitive
    mn mn' owner.omega_mem n hn
  have fv' := (map.function_l Z owner.omega owner.transitive owner'.transitive
    mn mn' nn length vv).mp fv
  obtain_dep ⟨gY, n₀, hn₀, fv₀, gfun⟩ := rep'.source_l Z family' system' limit'
  have en := fv₀.domain_eq_l Z.1 fv'
  subst n₀
  have v'J := rep'.index_l Z system' limit'
  obtain_dep ⟨_, _, _, inj⟩ := (system'.indices v').mp v'J
  obtain_dep ⟨r, hr, hra⟩ := ec_factor_l Z fv'
    ⟨by balance [fn0_function_l], inj⟩ (fun i _ hi => ⟨i, hi⟩)
  have idr i j (hij : Rd_entry_d i j r) : i = j := by
    obtain_dep ⟨x, _, hix⟩ := fv'.2.1 i (hr.bound_l hij).1
    balance [inj, ((hra.value_l hr fv' hij).mp hix)]
  have pull := ep_pull_id_l Z.1 gfun idr
  have same := ep_repr_pull_l Z system' limit'
    hn hn hr fv' hra pull rep' targetRep
  exact same ▸ originalMatch

/-- 联合 Skolem 见证定理的局部消费者。

`canonical` 只对当前存在指令实际读到的目标见证给出有限原支撑和复制
代表码；生产者把它变成较早模型中的匹配名字。联合定理原有的商比较、
赋值更新和两侧真值转移全部保留。 -/
theoremₛ js_cover_early_root_joint_skolem_witness_of_value_copy_l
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
    (canonical : ∀ y g₁, M.mem y U' → Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i y g₁ →
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν s g₁ →
      ∃ x, M.mem x U ∧ Rd_entry_d x y e ∧
        Js_early_skolem_value_copy_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ x y) :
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
  apply js_cover_early_root_joint_skolem_witness_l Z
    source target mx my root crit owner owner' mn mn' map κfixed low agree agree'
    length fF family family' system limit oa hx og order sx projectum lt uu left
    src dst bij transfer program instruction existsOp hE hE' hf hg assign truth
  intro y g₁ yU' update' trace'
  obtain_dep ⟨x, xU, xy, copy⟩ := canonical y g₁ yU' update' trace'
  have matched := js_early_skolem_match_of_value_copy_l Z
    source target mx my root crit owner owner' mn mn' map length family family'
    system limit system' limit' oa hx ob hy og order od hp sx sy skolem uu copy
  exact ⟨x, xU, xy, matched⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
