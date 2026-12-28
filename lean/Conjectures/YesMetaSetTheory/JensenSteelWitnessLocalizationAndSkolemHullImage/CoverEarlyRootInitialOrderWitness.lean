import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.CoverEarlyRootBoundedMinimumReading

/-! # Claim 5.23：用规范初段闭包定位最早见证

第 54 轮的局部化要求所有全局见证都落入候选域。这里只要求一个已知局部
候选 `r`，以及候选域包含 `r` 在原规范良序下的全部前驱。局部最小见证先
与 `r` 比较；任何更早的全局见证都会由初段闭包落入候选域，从而与局部
最小性矛盾。所得读法直接接回原有界 Skolem 式和第 54 轮商值消费者。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 已知局部候选及其规范初段闭包足以使局部最小见证成为全局最小见证。

    `initial` 只闭合 `r` 以下的真实规范序前驱，不要求所有全局见证局部化。
    证明先由局部最小性得到 `w ≤ r`，再把任何 `t < w` 转成 `t < r`，最后
    用候选域的传递性把 `t` 的全局见证记录还原为局部见证记录。 -/
theoremₛ js_early_skolem_initial_order_minimum_trace_l
    {A C X L u a i s x r : M.Domain}
    (sub : M.MemberSubset C X) (trC : M.TransitiveSet C)
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) L X)
    (predecessor_mem : ∀ t w, M.mem w X → Rd_entry_d t w L → M.mem t X)
    (hrC : M.mem r C)
    (hr : Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A C u a i s r)
    (initial : ∀ t, M.mem t X → Rd_entry_d t r L → M.mem t C) :
    Ra_sw_val_d (ZF.modelsKP Z) A C L u a i s x ↔ Ra_sw_val_d (ZF.modelsKP Z) A X L u a i s x := by
  have hrX : M.mem r X := sub r hrC
  have hrXpack : Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s r :=
    Js_early_skolem_witness_pack_d.mono_l sub hr
  constructor
  · rintro ⟨w, hw, hp, least, first⟩
    change Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A C u a i s w at hp
    have hwX : M.mem w X := sub w hw
    have hpX : Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s w :=
      Js_early_skolem_witness_pack_d.mono_l sub hp
    refine ⟨w, hwX, hpX, ?_, first⟩
    intro t tw hpt
    change Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s t at hpt
    have ht := predecessor_mem t w hwX tw
    have wr : w = r ∨ Rd_entry_d w r L := by
      rcases (order.linear.2.2 w hwX r hrX).imp_left
          ((ZF.modelsKP Z).1.eq_of_same_members w r) with hwr | hwr | hrw
      · exact Or.inl hwr
      · exact Or.inr hwr
      · exact (least r hrw hr).elim
    have htC : M.mem t C := by
      rcases wr with hwr | hwr
      · apply initial t ht
        simpa only [hwr] using tw
      · apply initial t ht
        exact order.linear.2.1.2 t ht w hwX r hrX tw hwr
    exact least t tw (Js_early_skolem_witness_pack_d.of_mem_l trC htC hpt)
  · rintro ⟨w, hw, hp, least, first⟩
    change Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s w at hp
    have hwC : M.mem w C := by
      rcases (order.linear.2.2 w hw r hrX).imp_left
          ((ZF.modelsKP Z).1.eq_of_same_members w r) with hwr | hwr | hrw
      · simpa only [hwr] using hrC
      · exact initial w hw hwr
      · exact (least r hrw hrXpack).elim
    refine ⟨w, hwC, Js_early_skolem_witness_pack_d.of_mem_l trC hwC hp, ?_, first⟩
    intro t ht hpt
    change Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A C u a i s t at hpt
    exact least t ht (Js_early_skolem_witness_pack_d.mono_l sub hpt)

/-- 原 Skolem 有界最小式在初段闭包条件下读出全局规范选值。 -/
theoremₛ js_early_skolem_initial_order_bounded_minimum_read_l
    {A C X L u a i s x r : M.Domain}
    (sub : M.MemberSubset C X) (trC : M.TransitiveSet C)
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) L X)
    (predecessor_mem : ∀ t w, M.mem w X → Rd_entry_d t w L → M.mem t X)
    (hrC : M.mem r C)
    (hr : Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A C u a i s r)
    (initial : ∀ t, M.mem t X → Rd_entry_d t r L → M.mem t C) :
    js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
      (js_early_skolem_bounded_minimum_env A C L u a i) s x ↔
      Ra_sw_val_d (ZF.modelsKP Z) A X L u a i s x :=
  (js_early_skolem_bounded_minimum_denote_l Z A C L u a i s x).trans
    (js_early_skolem_initial_order_minimum_trace_l Z sub trC order predecessor_mem hrC hr initial)

/-- 用每个输入各自的局部候选替换第 54 轮的全见证局部化前提，并保留其商值消费者。

    `candidate s hs` 只要求是局部见证，不要求是局部或全局最小值。`initial`
    对同一输入闭合该候选以下的全部原规范序前驱。 -/
theoremₛ js_early_skolem_value_of_initial_order_bounded_minimum_l
    {ω κ ℓ X R c A Cw L u a i F J O B A₀ p T S q C W n v D U : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X R) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) L X)
    (predecessor_mem : ∀ t w, M.mem w X → Rd_entry_d t w L → M.mem t X)
    (hA : M.mem A X) (hCw : M.mem Cw X) (hL : M.mem L X) (hu : M.mem u X)
    (sub : M.MemberSubset Cw X) (trCw : M.TransitiveSet Cw)
    (candidate : ∀ s, M.mem s D → M.Domain)
    (candidate_mem : ∀ s (hs : M.mem s D), M.mem (candidate s hs) Cw)
    (candidate_pack : ∀ s (hs : M.mem s D),
      Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A Cw u a i s (candidate s hs))
    (initial : ∀ s (hs : M.mem s D) t, M.mem t X →
      Rd_entry_d t (candidate s hs) L → M.mem t Cw)
    (family : Em_source_d ω κ ℓ X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O B A₀ p T S)
    (limit : Di_limit_d A₀ p T S q C W)
    (hn : M.mem n ω) (vJ : M.mem v J) (vf : Fn0_d n ℓ v)
    (space : Ep_space_d κ n D) (hD : M.mem D X) (hU : M.mem U X)
    (ha : M.mem a X) (hi : M.mem i X)
    (total : ∀ s, M.mem s D →
      ∃ x, M.mem x U ∧ Ra_sw_val_d (ZF.modelsKP Z) A X L u a i s x) :
    ∃ H, M.mem H C ∧ Js_early_skolem_value_d (ZF.modelsKP Z) ω κ ℓ X A L u q H := by
  let φ := js_early_skolem_bounded_minimum_schema
  let ρ := js_early_skolem_bounded_minimum_env A Cw L u a i
  have params : ∀ j, M.mem (ρ.bound j) X := by
    intro j
    dsimp [ρ, js_early_skolem_bounded_minimum_env]
    exact Fin.cases hA (Fin.cases hCw (Fin.cases hL (Fin.cases hu (Fin.cases ha (fun _ => hi))))) j
  have read : ∀ s x, M.mem s D → M.mem x X →
      (φ.toBinarySchema.denote ρ s x ↔ Ra_sw_val_d (ZF.modelsKP Z) A X L u a i s x) := by
    intro s x hs _hx
    simpa only [φ, ρ] using
      js_early_skolem_initial_order_bounded_minimum_read_l Z sub trCw order predecessor_mem
        (candidate_mem s hs) (candidate_pack s hs) (initial s hs)
  exact js_early_skolem_value_of_bounded_choice_l Z
    source model theory order family system limit hn vJ vf space hD hU ha hi
    φ.toBinarySchema ρ φ.delta0 params read total

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
