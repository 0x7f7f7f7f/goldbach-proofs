import Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight.CoverEarlyRootInternalJensenNameCopy
import Conjectures.YesMetaSetTheory.JensenSteelInternalCardinalsAndSkolemValues.CoverEarlyRootInternalJensenOrder

/-! # Claim 5.23：第一份 Jensen Skolem 名字匹配

源内 Jensen 微层的有界最小式先给出一份实际有限支撑名字。真实根复制在原
有限 κ 幂上逐点读取同一规范最小检验，随后在实际目标极限中取得商代表。
第一份匹配因此不作为前提输入；第 59 轮定理再由这份实际配对代表确定同一
源商值的全部规范复制。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在原有限 κ 幂上复制一张规范 Skolem 图，并保留逐点评估方程。

`D` 是实际复制源参数所在的共同低段。临界点固定证书固定每个坐标，
`Spred_s1map_d.sw_graph_l` 在同一低段保持规范最小检验，因此真实限制既是
目标规范图，也逐点等于原图与根嵌入的复合。
-/
theoremₛ js_early_skolem_internal_jensen_graph_copy_l
    {ω κ κ' K K' X R Y S c d π A B α β γ δ L P c₀ d₀ R₀ S₀
      u₀ u₁ a a' i i' n D f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d₀ Y B S₀)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d₀ S₀ π sx.1 sy.1)
    (uu : Rd_entry_d u₀ u₁ π) (aa : Rd_entry_d a a' π) (ii : Rd_entry_d i i' π)
    (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (fX : M.mem f X) (ff : Js_early_skolem_graph_d (ZF.modelsKP Z) D A X L u₀ a i f) :
    ∃ g, M.mem g Y ∧ Js_early_skolem_graph_d (ZF.modelsKP Z) D B Y P u₁ a' i' g ∧
      Js_early_root_rep_d π D Y f g ∧
      ∀ s x y, M.mem s D → Rd_entry_d s x f → Rd_entry_d x y π → Rd_entry_d s y g := by
  obtain_dep ⟨g, rootCopy⟩ :=
    js_cover_early_root_representative_l Z source target mx my root crit hn space fX ff.1
  obtain_dep ⟨gY, gg, _, _, _⟩ := rootCopy.read_l Z target.transitive
  have move := rootCopy.value_l Z source target mx my root crit hn space
  have value s (hs : M.mem s D) := skolem.sw_graph_l Z oa hx ob hy og hl od hp sx sy uu aa ii
    (js_cover_fixed_critical_tuple_l Z source target mx my root crit.image crit.fixed hn space hs)
  refine ⟨g, gY, ⟨gg, ?_⟩, rootCopy, ?_⟩
  · intro s y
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
  · intro s x y hs fx xy
    exact (move s x y hs xy).mp fx

/-- 从源内 Jensen 有界最小构造第一份实际匹配，并确定其目标商值。

共同低段是源名字的实际有限支撑 `D`。根临界点证书固定该有限幂中的每个
坐标，`Spred_s1map_d` 则在 `D` 上逐点保持规范 Skolem 最小检验。真实复制
与目标商代表均由既有定理构造；本定理不要求已知匹配、目标代表或商值相等。
-/
theoremₛ js_early_skolem_first_jensen_name_match_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W
      J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α β γ δ L P c₀ d₀ R₀ S₁ ρ u₀ u₁ a i n v D U : M.Domain}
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
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (targetLevel : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (orderValue : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (targetOrder : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d₀ Y B S₁)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d₀ S₁ π sx.1 sy.1)
    (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (uu : Rd_entry_d u₀ u₁ π)
    (hA : M.mem A X) (hu : M.mem u₀ X)
    (hn : M.mem n ω) (vJ : M.mem v J) (vf : Fn0_d n ℓ v)
    (space : Ep_space_d κ n D) (hD : M.mem D X) (hU : M.mem U X)
    (ha : M.mem a X) (hi : M.mem i X)
    (rows : ∀ s, M.mem s D → ∃ r, M.mem r X ∧
      Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u₀ a i s r)
    (total : ∀ s, M.mem s D → ∃ x, M.mem x U ∧
      Ra_sw_val_d (ZF.modelsKP Z) A X L u₀ a i s x) :
    ∃ H H', M.mem H C ∧ M.mem H' C' ∧
      Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H' ∧
      Js_early_skolem_value_copy_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H' := by
  obtain_dep ⟨Cw, Smin, _, _, params, read⟩ :=
    js_early_skolem_uniform_internal_jensen_minimum_read_l Z
      source mx theory oa level og orderValue hA hu hn space hD ha hi rows
  let schema := js_early_skolem_bounded_minimum_schema
  let env := js_early_skolem_bounded_minimum_env A Cw Smin u₀ a i
  have witnesses : ∀ s, M.mem s D → ∃ x, M.mem x U ∧ schema.toBinarySchema.denote env s x := by
    intro s hs
    obtain_dep ⟨x, hx, chosen⟩ := total s hs
    exact ⟨x, hx, (read s hs x (source.transitive U hU x hx)).mpr chosen⟩
  obtain_dep ⟨f, hfX, ffU, selected⟩ :=
    sc_uniform_source_l Z source.omega source.transitive mx theory
      schema.toBinarySchema schema.delta0 env params hD hU witnesses
  have order := (ra_order_coherence_l (ZF.models_kpi_l Z) og orderValue).2.1
  have ff : Js_early_skolem_graph_d (ZF.modelsKP Z) D A X L u₀ a i f := by
    refine ⟨ffU.mono_target_l (source.transitive U hU), fun s x => ⟨?_, ?_⟩⟩
    · intro sx
      obtain ⟨hs, hx⟩ := ffU.bound_l sx
      have xX := source.transitive U hU x hx
      exact ⟨hs, xX, (read s hs x xX).mp (selected s x sx)⟩
    · rintro ⟨hs, _, chosen⟩
      obtain_dep ⟨y, hy, sy⟩ := ffU.2.1 s hs
      have vy := (read s hs y (source.transitive U hU y hy)).mp (selected s y sy)
      exact (Ra_sw_val_d.unique_l vy chosen order) ▸ sy
  obtain_dep ⟨H, hHC, rep⟩ := ep_repr_exists_l Z family system limit vJ vf space hfX ff.1
  have alg := owner.algebra_l (ZF.modelsKP Z)
  have vN := sc_finite_function_l (ZF.modelsKP Z) owner.omega owner.transitive alg.pair alg.union owner.omega_mem
    (owner.transitive ℓ (map.1.1.input_mem_of_pairMember length)) hn vf
  obtain_dep ⟨v', _, vv⟩ := map.1.1.2.2 v vN
  have v'J := (system'.indices v').mpr (ec_support_image_l Z owner.omega owner.transitive
    owner'.transitive mn mn' map owner.omega_mem length vv ((system.indices v).mp vJ))
  have nn := map.natural_l Z owner.omega owner.transitive owner'.transitive
    mn mn' owner.omega_mem n hn
  have vf' := (map.function_l Z owner.omega owner.transitive owner'.transitive
    mn mn' nn length vv).mp vf
  obtain_dep ⟨a', _, aa⟩ := root.1.1.2.2 a ha
  obtain_dep ⟨i', _, ii⟩ := root.1.1.2.2 i hi
  obtain_dep ⟨g, gY, gg, rootCopy, _⟩ :=
    js_early_skolem_internal_jensen_graph_copy_l Z
      source target mx my root crit oa level ob targetLevel og orderValue od targetOrder
      sx sy skolem uu aa ii hn space hfX ff
  obtain_dep ⟨H', hC', rep'⟩ :=
    ep_repr_exists_l Z family' system' limit' v'J vf' space gY gg.1
  have known : Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H' :=
    ⟨n, hn, D, v, v', f, g, a, a', i, i', vf, space, vv, aa, ii, ff, gg, rootCopy, rep, rep'⟩
  have valueCopy := js_early_skolem_value_copy_of_representative_l Z
    source target mx my root crit owner owner' mn mn' map
    κfixed low agree agree' length fF family family' system limit system' limit'
    oa level og orderValue sx projectum lt uu known
  exact ⟨H, H', hHC, hC', known, valueCopy⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
