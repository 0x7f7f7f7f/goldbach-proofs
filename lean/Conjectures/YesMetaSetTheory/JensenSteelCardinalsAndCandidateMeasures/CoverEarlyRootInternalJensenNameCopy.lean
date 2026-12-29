import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootCanonicalCopyRepresentative.CoverEarlyRootExistentialNameProducer
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism.CoverEarlyRootSkolemNameAtoms

/-! # 规范 Jensen 名字的实际目标代表

同一实际源商值的一份已知匹配，决定每份规范复制在目标商中的值。构造另一
份复制的目标代表并通过实际跨支撑原子比较证明两者相等。这个结论直接给出
存在指令消费者所需的 `Js_early_skolem_value_copy_d`。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从一份实际跨支撑匹配读出源名字，并为每一份复制确定相同目标商值。 -/
theoremₛ js_early_skolem_value_copy_of_representative_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W
      J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α γ L P c₀ R₀ ρ u₀ u₁ H y : M.Domain}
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
    (known : Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H y) :
    Js_early_skolem_value_copy_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H y := by
  have value : Js_early_skolem_value_d (ZF.modelsKP Z) ω κ ℓ X A L u₀ q H := by
    obtain_dep ⟨m, hm, D, v, _, f, _, a, _, i, _, hv, space, _, aa, ii, ff, _, _, rep, _⟩ := known
    exact ⟨m, hm, D, v, f, a, root.1.1.input_mem_of_pairMember aa,
      i, root.1.1.input_mem_of_pairMember ii, hv, space, ff, rep⟩
  refine ⟨value, ?_⟩
  intro n D v f a i a' i' v' g hn fv space ff rep aa ii vv gg fg
  have nn := map.natural_l Z owner.omega owner.transitive owner'.transitive
    mn mn' owner.omega_mem n hn
  have fv' := (map.function_l Z owner.omega owner.transitive owner'.transitive
    mn mn' nn length vv).mp fv
  have vJ := rep.index_l Z system limit
  obtain_dep ⟨_, _, _, inj⟩ := (system.indices v).mp vJ
  have v'J := (system'.indices v').mpr (ec_support_image_l Z owner.omega owner.transitive
    owner'.transitive mn mn' map owner.omega_mem length vv ⟨n, hn, fv, inj⟩)
  obtain_dep ⟨gY, gfun, _, _, _⟩ := fg.read_l Z target.transitive
  obtain_dep ⟨z, _, repG⟩ := ep_repr_exists_l Z family' system' limit' v'J fv' space gY gfun
  have other : Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H z :=
    ⟨n, hn, D, v, v', f, g, a, a', i, i',
      fv, space, vv, aa, ii, ff, gg, fg, rep, repG⟩
  have atoms := js_early_skolem_match_atoms_l Z
    source target mx my root crit owner owner' mn mn' map
    κfixed low agree agree' length fF family family' system limit system' limit'
    oa hx og order sx projectum lt uu known other
  have zy : z = y := (atoms.1.mp rfl).symm
  exact zy ▸ repG

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
