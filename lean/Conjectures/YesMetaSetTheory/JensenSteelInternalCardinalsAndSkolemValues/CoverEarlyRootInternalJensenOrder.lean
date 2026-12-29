import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootBoundedCanonicalChoice.CoverEarlyRootCanonicalSkolemChoice
import Conjectures.YesMetaSetTheory.JensenSteelMiniUniverseAndSkolemWitnesses.CoverEarlyRootUniformJensenCut

/-! # Claim 5.23：源内 Jensen 局部序的有界最小读法

统一见证行的值域落在一个实际有序微层中。用该微层的局部规范良序作
有界最小化，再通过初段比较精确读回原载体的全局规范选值。局部序、
截口载体和统一化参数都属于源，因此原有界选择定理直接构造源内商值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 局部良序的初段最小值与全局规范最小值相同。

    `initial` 给出两种关系的精确初段比较；`boundS` 保证局部前驱仍在
    截口中。反向用一个已知局部候选把全局最小值定位回该初段。 -/
theoremₛ js_early_skolem_internal_order_minimum_trace_l
    {A D X S L u a i s x r : M.Domain}
    (sub : M.MemberSubset D X) (trD : M.TransitiveSet D)
    (boundS : Rw_bound_d D S) (initial : Rw_end_d D S X L)
    (woL : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) L X)
    (hrD : M.mem r D)
    (hr : Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A D u a i s r) :
    Ra_sw_val_d (ZF.modelsKP Z) A D S u a i s x ↔ Ra_sw_val_d (ZF.modelsKP Z) A X L u a i s x := by
  have hrX : M.mem r X := sub r hrD
  have hrGlobal : Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s r :=
    Js_early_skolem_witness_pack_d.mono_l sub hr
  constructor
  · rintro ⟨w, hwD, hp, least, first⟩
    change Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A D u a i s w at hp
    refine ⟨w, sub w hwD,
      Js_early_skolem_witness_pack_d.mono_l sub hp, ?_, first⟩
    intro t edgeL hpt
    change Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s t at hpt
    have prior := (initial.2 t w hwD).mp edgeL
    exact least t prior.2
      (Js_early_skolem_witness_pack_d.of_mem_l trD prior.1 hpt)
  · rintro ⟨w, hwX, hp, least, first⟩
    change Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s w at hp
    have hwD : M.mem w D := by
      rcases (woL.linear.2.2 w hwX r hrX).imp_left
          ((ZF.modelsKP Z).1.eq_of_same_members w r) with hwr | hwr | hrw
      · simpa only [hwr] using hrD
      · exact ((initial.2 w r hrD).mp hwr).1
      · exact (least r hrw hrGlobal).elim
    refine ⟨w, hwD,
      Js_early_skolem_witness_pack_d.of_mem_l trD hwD hp, ?_, first⟩
    intro t edgeS hpt
    change Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A D u a i s t at hpt
    have htD : M.mem t D := (boundS.entry_l edgeS).1
    have edgeL : Rd_entry_d t w L := ((initial.2 t w hwD).mpr ⟨htD, edgeS⟩)
    exact least t edgeL (Js_early_skolem_witness_pack_d.mono_l sub hpt)

/-- 从源内实际 Jensen 微层取得局部序、源内载体和精确初段比较。

    局部序的源成员性通过完整递归历史取得：历史证书的传递界含有状态
    配对，因而含有微层载体及其良序。 -/
theoremₛ js_early_skolem_internal_order_carrier_l
    {A α γ X L E : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d A α X)
    (og : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (hE : M.mem E X) :
    ∃ D S, M.mem D X ∧ M.mem S X ∧ M.TransitiveSet D ∧
      M.MemberSubset D X ∧ M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) S D ∧
      Rw_end_d D S X L ∧ Rw_bound_d D S ∧ M.MemberSubset E D := by
  let Kpi := ZF.models_kpi_l Z
  let kp := ZF.modelsKP Z
  obtain_dep ⟨b, D, hDX, S, ob, hDS, hED⟩ :=
    ja_order_cover_l Z oa level hE
  have coherence := ra_order_coherence_l Kpi ob hDS
  have trD : M.TransitiveSet D := coherence.1
  have initial : Rw_end_d D S X L :=
    ra_order_inside_l Kpi ob og hDS order hDX
  have hSX : M.mem S X := by
    obtain_dep ⟨p, rec, pair⟩ := hDS
    obtain_dep ⟨T, hTX, tt, pt, _⟩ :=
      ra_order_history_in_l Kpi (ja_value_closed_l Kpi oa level)
        (ja_value_trans_l Kpi level) hDX ob rec pair
    exact (ja_value_trans_l Kpi level) T hTX S (po_pair_bound_l tt pt pair).2
  have boundS : Rw_bound_d D S := by
    obtain_dep ⟨Y, unionD, unionS, read⟩ := ra_order_value_equation_l Kpi hDS
    intro p hpS
    obtain_dep ⟨T, R, hTR, hpR⟩ := (rp_union_entry_l unionS p).mp hpS
    obtain_dep ⟨b', hb', V, Q, old, step⟩ := (read T R).mp hTR
    have bounded := (ra_order_step_correct_l kp
      (ra_order_coherence_l Kpi (ob.mem hb') old).2.1 step).2.2.1
    obtain_dep ⟨x, hxT, y, hyT, tag⟩ := bounded p hpR
    exact ⟨x, (rp_union_entry_l unionD x).mpr ⟨T, R, hTR, hxT⟩,
      y, (rp_union_entry_l unionD y).mpr ⟨T, R, hTR, hyT⟩, tag⟩
  have subED : M.MemberSubset E D := fun r hr => trD E hED r hr
  exact ⟨D, S, hDX, hSX, trD, initial.1, coherence.2.1, initial, boundS, subED⟩

/-- 统一见证行使用同一个源内微层序；其有界最小式及全部参数落源。 -/
theoremₛ js_early_skolem_uniform_internal_jensen_minimum_read_l
    {ω κ K X R c A L u a i n D α γ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α X)
    (og : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (hA : M.mem A X) (hu : M.mem u X)
    (hn : M.mem n ω) (space : Ep_space_d κ n D) (hD : M.mem D X)
    (ha : M.mem a X) (hi : M.mem i X)
    (rows : ∀ s, M.mem s D → ∃ r, M.mem r X ∧
      Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s r) :
    ∃ Cw S, M.mem Cw X ∧ M.mem S X ∧
      (∀ j, M.mem ((js_early_skolem_bounded_minimum_env A Cw S u a i).bound j) X) ∧
      ∀ s, M.mem s D → ∀ x, M.mem x X →
        (js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
          (js_early_skolem_bounded_minimum_env A Cw S u a i) s x ↔
          Ra_sw_val_d (ZF.modelsKP Z) A X L u a i s x) := by
  let Kpi := ZF.models_kpi_l Z
  obtain_dep ⟨f, E, _, hE, ff, row⟩ :=
    js_early_skolem_uniform_witness_carrier_l Z source model theory hn space hD hA hu ha hi rows
  obtain_dep ⟨Cw, S, hCw, hS, trCw, subCw, _woS, initial, boundS, subEC⟩ :=
    js_early_skolem_internal_order_carrier_l Z oa level og order hE
  have woL : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) L X :=
    (ra_order_coherence_l Kpi og order).2.1
  have params : ∀ j,
      M.mem ((js_early_skolem_bounded_minimum_env A Cw S u a i).bound j) X := by
    intro j
    dsimp [js_early_skolem_bounded_minimum_env]
    exact Fin.cases hA (Fin.cases hCw (Fin.cases hS (Fin.cases hu (Fin.cases ha (fun _ => hi))))) j
  refine ⟨Cw, S, hCw, hS, params, ?_⟩
  intro s hs x _hx
  obtain_dep ⟨r, hr, sr⟩ := ff.2.1 s hs
  have hrCw : M.mem r Cw := subEC r hr
  have packCw : Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A Cw u a i s r :=
    Js_early_skolem_witness_pack_d.of_mem_l trCw hrCw (row s r sr)
  have trace := js_early_skolem_internal_order_minimum_trace_l Z
    (s := s) (x := x) (r := r) subCw trCw boundS initial woL hrCw packCw
  exact (js_early_skolem_bounded_minimum_denote_l Z A Cw S u a i s x).trans trace

/-- 用源内 Jensen 局部序的有界最小图构造原商值。 -/
theoremₛ js_early_skolem_value_of_internal_jensen_order_bounded_minimum_l
    {ω κ ℓ X R c A L u a i F J O B A₀ p T S q C W n v D U α γ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X R) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α X)
    (og : M.IsOrdinal γ) (orderValue : Ra_order_value_d A γ X L)
    (family : Em_source_d ω κ ℓ X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O B A₀ p T S)
    (limit : Di_limit_d A₀ p T S q C W)
    (hA : M.mem A X) (hu : M.mem u X)
    (hn : M.mem n ω) (vJ : M.mem v J) (vf : Fn0_d n ℓ v)
    (space : Ep_space_d κ n D) (hD : M.mem D X) (hU : M.mem U X)
    (ha : M.mem a X) (hi : M.mem i X)
    (rows : ∀ s, M.mem s D → ∃ r, M.mem r X ∧
      Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s r)
    (total : ∀ s, M.mem s D →
      ∃ x, M.mem x U ∧ Ra_sw_val_d (ZF.modelsKP Z) A X L u a i s x) :
    ∃ H, M.mem H C ∧ Js_early_skolem_value_d (ZF.modelsKP Z) ω κ ℓ X A L u q H := by
  let Kpi := ZF.models_kpi_l Z
  have order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) L X :=
    (ra_order_coherence_l Kpi og orderValue).2.1
  obtain_dep ⟨Cw, S₀, _hCw, _hS, params, read⟩ :=
    js_early_skolem_uniform_internal_jensen_minimum_read_l Z
      source model theory oa level og orderValue hA hu hn space hD ha hi rows
  let φ := js_early_skolem_bounded_minimum_schema
  let ρ := js_early_skolem_bounded_minimum_env A Cw S₀ u a i
  have paramsρ : ∀ j, M.mem (ρ.bound j) X := by
    simpa only [ρ] using params
  have readφ : ∀ s x, M.mem s D → M.mem x X →
      (φ.toBinarySchema.denote ρ s x ↔ Ra_sw_val_d (ZF.modelsKP Z) A X L u a i s x) := by
    exact fun s x hs hx => read s hs x hx
  exact js_early_skolem_value_of_bounded_choice_l Z
    source model theory order family system limit hn vJ vf space hD hU ha hi
    φ.toBinarySchema ρ φ.delta0 paramsρ readφ total

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
