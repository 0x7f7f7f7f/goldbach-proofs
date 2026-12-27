import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemCommonSupport.CoverEarlyRootSkolemReindexValues

/-! # 已有极限中的第一度 Skolem 名字

用实际函数的行核验规范选值。一个商值可以有多份名字，复制时保留
原支撑、所属腿上的像和施加腿给出的函数限制。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}
variable (k : M.Models KP) in
set_predicate Js_early_skolem_graph_d / js_early_skolem_graph_m (D A X L u a i f) in M using k, k.1 :=
  ⟪Fn0_d(D, X, f) ∧ ∀ s x, rd_entry0_sat_l(s, x, f) ↔ s ∈ D ∧ x ∈ X ∧ Ra_sw_val_d(A, X, L, u, a, i, s, x)⟫

variable (k : M.Models KP) in
set_predicate Js_early_skolem_value_d / js_early_skolem_value_m (ω κ ℓ X A L u q H) in M using k, k.1 :=
  ⟪∃ n ∈ ω, ∃ D v f, ∃ a ∈ X, ∃ i ∈ X, Fn0_d(n, ℓ, v) ∧ Ep_space_d(κ, n, D) ∧
    Js_early_skolem_graph_d(D, A, X, L, u, a, i, f) ∧ Ep_repr_d(q, v, f, H)⟫

variable (k : M.Models KP) in
set_predicate Js_early_skolem_match_d / js_early_skolem_match_m
    (ω κ ℓ X Y A B L P u u' q q' π σ H H') in M using k, k.1 :=
  ⟪∃ n ∈ ω, ∃ D v v' f g a a' i i', Fn0_d(n, ℓ, v) ∧ Ep_space_d(κ, n, D) ∧
    rd_entry0_sat_l(v, v', σ) ∧ rd_entry0_sat_l(a, a', π) ∧ rd_entry0_sat_l(i, i', π) ∧
    Js_early_skolem_graph_d(D, A, X, L, u, a, i, f) ∧ Js_early_skolem_graph_d(D, B, Y, P, u', a', i', g) ∧
    Js_early_root_rep_d(π, D, Y, f, g) ∧ Ep_repr_d(q, v, f, H) ∧ Ep_repr_d(q', v', g, H')⟫

variable (Z : M.Models ZF)

/-- 取实际根像的限制，并核验这张源内图也精确读取搬运后的 Skolem 名字。 -/
private theoremₛ js_early_skolem_restrict_l
    {ω κ κ' K K' X R Y S c d π A B α β γ δ L P c₀ d₀ R₀ S₀
      u₀ u₁ a a' i i' n D f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d₀ Y B S₀)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d₀ S₀ π sx.1 sy.1)
    (uu : Rd_entry_d u₀ u₁ π) (aa : Rd_entry_d a a' π) (ii : Rd_entry_d i i' π)
    (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (fX : M.mem f X) (ff : Js_early_skolem_graph_d (ZF.modelsKP Z) D A X L u₀ a i f) :
    ∃ g, M.mem g Y ∧ Js_early_skolem_graph_d (ZF.modelsKP Z) D B Y P u₁ a' i' g ∧ Js_early_root_rep_d π D Y f g := by
  obtain_dep ⟨g, copy⟩ := js_cover_early_root_representative_l Z source target mx my root crit hn space fX ff.1
  obtain_dep ⟨gY, gg, _, _, _⟩ := copy.read_l Z target.transitive
  have move := copy.value_l Z source target mx my root crit hn space
  have value s (hs : M.mem s D) := skolem.sw_graph_l Z oa hx ob hy og hl od hp sx sy uu aa ii
    (js_cover_fixed_critical_tuple_l Z source target mx my root crit.image crit.fixed hn space hs)
  refine ⟨g, gY, ⟨gg, ?_⟩, copy⟩
  intro s y
  constructor
  · intro sy'
    obtain ⟨hs, yY⟩ := gg.bound_l sy'
    obtain_dep ⟨x, xX, sx'⟩ := ff.1.2.1 s hs
    obtain_dep ⟨z, zY, xz⟩ := root.1.1.2.2 x xX
    have sz := (move s x z hs xz).mp sx'
    have same := gg.2.2 s hs z zY y yY sz sy'
    have val := ((value s hs).1 x z xz).mp ((ff.2 s x).mp sx').2.2
    exact ⟨hs, yY, same ▸ val⟩
  · rintro ⟨hs, yY, val⟩
    obtain_dep ⟨x, xy, val₀⟩ := (value s hs).2 y yY val
    exact (move s x y hs xy).mp ((ff.2 s x).mpr ⟨hs, root.1.1.input_mem_of_pairMember xy, val₀⟩)

/-- 从一份原商名字和两条原嵌入构造目标商名字。目标证书使用同一个已有极限。 -/
theoremₛ js_early_skolem_match_exists_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α β γ δ L P c₀ d₀ R₀ S₁ u₀ u₁ H : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T') (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (length : Rd_entry_d ℓ ℓ' σ)
    (family : Em_source_d ω κ ℓ X F) (family' : Em_source_d ω κ ℓ' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀) (limit : Di_limit_d A₀ p₀ T₀ S₀ q C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ' Y S F' J' O' Z₀' A₀' p₀' T₀' S₀') (limit' : Di_limit_d A₀' p₀' T₀' S₀' q' C' W')
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d₀ Y B S₁)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d₀ S₁ π sx.1 sy.1)
    (uu : Rd_entry_d u₀ u₁ π) (name : Js_early_skolem_value_d (ZF.modelsKP Z) ω κ ℓ X A L u₀ q H) :
    ∃ H', M.mem H' C' ∧ Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H' := by
  obtain_dep ⟨n, hn, D, v, f, a, aX, i, iX, fv, space, ff, rep⟩ := name
  have vJ := rep.index_l Z system limit
  have alg := owner.algebra_l (ZF.modelsKP Z)
  have vN := sc_finite_function_l (ZF.modelsKP Z) owner.omega owner.transitive alg.pair alg.union owner.omega_mem
    (owner.transitive ℓ (map.1.1.input_mem_of_pairMember length)) hn fv
  obtain_dep ⟨v', _, vv⟩ := map.1.1.2.2 v vN
  have v'J := (system'.indices v').mpr (ec_support_image_l Z owner.omega owner.transitive owner'.transitive
    mn mn' map owner.omega_mem length vv ((system.indices v).mp vJ))
  have nn := map.natural_l Z owner.omega owner.transitive owner'.transitive mn mn' owner.omega_mem n hn
  have fv' := (map.function_l Z owner.omega owner.transitive owner'.transitive mn mn' nn length vv).mp fv
  obtain_dep ⟨a', _, aa⟩ := root.1.1.2.2 a aX
  obtain_dep ⟨i', _, ii⟩ := root.1.1.2.2 i iX
  have fX := (rep.source_l Z family system limit).1
  obtain_dep ⟨g, gY, gg, copy⟩ := js_early_skolem_restrict_l Z source target mx my root crit
    oa hx ob hy og hl od hp sx sy skolem uu aa ii hn space fX ff
  obtain_dep ⟨H', hC', rep'⟩ := ep_repr_exists_l Z family' system' limit' v'J fv' space gY gg.1
  exact ⟨H', hC', n, hn, D, v, v', f, g, a, a', i, i', fv, space, vv, aa, ii, ff, gg, copy, rep, rep'⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
