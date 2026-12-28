import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootBoundedCanonicalChoice.CoverEarlyRootCanonicalSkolemChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolem

/-! # Claim 5.23：有界最小见证的规范读法

把返回值和局部真值的五个见证组成记录，在真实有界候选域内排除规范良序
中的全部更早记录。全局见证局部化把这一有界最小值读回原载体的规范选值；
所得二元 Δ₀ 式直接实例化第 53 轮的有界选择定理，不再输入抽象 `read`。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 规范 Skolem 见证的有限有界矩阵：返回值、两个微层、真值及其程序见证。
    该定义只陈述矩阵本身，不陈述最小性或规范选值。 -/
def Js_early_skolem_witness_pack_d
    (k : M.Models KP) (A V u a i s w : M.Domain) : Prop :=
  ∃ v : Fin 5 → M.Domain, (∀ j, M.mem (v j) V) ∧ Rt_tuple_d v w ∧
    Ra_cut_d A (v 1) (v 2) ∧ Ra_swc_d k (v 0) (v 1) (v 2) (v 3) (v 4) u a i s

theoremₛ Js_early_skolem_witness_pack_d.mono_l
    {k : M.Models KP} {A V W u a i s w : M.Domain}
    (sub : M.MemberSubset V W)
    (h : Js_early_skolem_witness_pack_d k A V u a i s w) :
    Js_early_skolem_witness_pack_d k A W u a i s w := by
  obtain_dep ⟨v, hv, tag, cut, cert⟩ := h
  exact ⟨v, fun j => sub (v j) (hv j), tag, cut, cert⟩

/-- 记录属于传递候选域时，记录的全部有限分量也属于该候选域。 -/
theoremₛ Js_early_skolem_witness_pack_d.of_mem_l
    {k : M.Models KP} {A V W u a i s w : M.Domain}
    (tr : M.TransitiveSet W) (hw : M.mem w W)
    (h : Js_early_skolem_witness_pack_d k A V u a i s w) :
    Js_early_skolem_witness_pack_d k A W u a i s w := by
  obtain_dep ⟨v, _, tag, cut, cert⟩ := h
  have hv : ∀ j, M.mem (v j) W := Rt_tuple_d.members_l (k := 4) tag tr hw
  exact ⟨v, hv, tag, cut, cert⟩

/-- 参数依次为谓词、有界候选域、规范良序、参数、程序和输入；两个二元槽为输入和输出。 -/
noncomputable def js_early_skolem_bounded_minimum_schema : Delta0BinarySchema 6 where
  code := closedₛ ra_sw_val0_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 1) .newest
  delta0 := deltaₛ ra_sw_val0_delta_l ..

noncomputable def js_early_skolem_bounded_minimum_env
    (A C L u a i : M.Domain) : Env M 6 :=
  ⟨Fin.cases A (Fin.cases C (Fin.cases L (Fin.cases u (Fin.cases a (fun _ => i))))),
    fun _ => A⟩

/-- 有界最小值式在候选域上正好读取原规范选值。 -/
theoremₛ js_early_skolem_bounded_minimum_denote_l
    (A C L u a i s x : M.Domain) :
    js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
      (js_early_skolem_bounded_minimum_env A C L u a i) s x ↔
      Ra_sw_val_d (ZF.modelsKP Z) A C L u a i s x := by
  simp only [schema_read, js_early_skolem_bounded_minimum_schema,
    js_early_skolem_bounded_minimum_env, ra_sw_val0_sat_l (ZF.modelsKP Z), ra_sw_val0_iff_l]
  rfl

/-- 若所有原见证记录都落入传递候选域，则候选域内的最小值就是原最小值。
    反向只使用候选域包含于原域；正向用全局局部化排除原域中所有更早见证。 -/
theoremₛ js_early_skolem_witness_minimum_trace_l
    {A C X L u a i s x : M.Domain}
    (sub : M.MemberSubset C X) (trC : M.TransitiveSet C)
    (localize : ∀ w, Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s w → M.mem w C) :
    Ra_sw_val_d (ZF.modelsKP Z) A C L u a i s x ↔ Ra_sw_val_d (ZF.modelsKP Z) A X L u a i s x := by
  constructor
  · rintro ⟨w, hw, hp, least, first⟩
    change Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A C u a i s w at hp
    refine ⟨w, sub w hw, Js_early_skolem_witness_pack_d.mono_l sub hp, ?_, first⟩
    intro t ht hpt
    change Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s t at hpt
    exact least t ht (Js_early_skolem_witness_pack_d.of_mem_l trC (localize t hpt) hpt)
  · rintro ⟨w, hw, hp, least, first⟩
    change Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s w at hp
    have hwC := localize w hp
    refine ⟨w, hwC, Js_early_skolem_witness_pack_d.of_mem_l trC hwC hp, ?_, first⟩
    intro t ht hpt
    change Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A C u a i s t at hpt
    exact least t ht (Js_early_skolem_witness_pack_d.mono_l sub hpt)

/-- 消去抽象 `read` 的双向读法：有界候选域中的最小见证等价于原 `Ra_sw_val_d`。 -/
theoremₛ js_early_skolem_bounded_minimum_read_l
    {A C X L u a i s x : M.Domain}
    (sub : M.MemberSubset C X) (trC : M.TransitiveSet C)
    (localize : ∀ w, Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s w → M.mem w C) :
    js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
      (js_early_skolem_bounded_minimum_env A C L u a i) s x ↔
      Ra_sw_val_d (ZF.modelsKP Z) A X L u a i s x :=
  (js_early_skolem_bounded_minimum_denote_l Z A C L u a i s x).trans
    (js_early_skolem_witness_minimum_trace_l Z sub trC localize)

/-- 用实际有界候选域和规范良序构造最小见证式，并直接回接第 53 轮选择定理。
    `localize` 只要求所有有限见证记录落入 `Cw`，不输入最小性、选值语义或待求图。 -/
theoremₛ js_early_skolem_value_of_bounded_minimum_l
    {ω κ ℓ X R c A Cw L u a i F J O B A₀ p T S q C W n v D U : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X R) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) L X)
    (hA : M.mem A X) (hCw : M.mem Cw X) (hL : M.mem L X) (hu : M.mem u X)
    (sub : M.MemberSubset Cw X) (trCw : M.TransitiveSet Cw)
    (localize : ∀ s, M.mem s D → ∀ w,
      Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s w → M.mem w Cw)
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
      js_early_skolem_bounded_minimum_read_l Z sub trCw (localize s hs)
  exact js_early_skolem_value_of_bounded_choice_l Z
    source model theory order family system limit hn vJ vf space hD hU ha hi
    φ.toBinarySchema ρ φ.delta0 params read total

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
