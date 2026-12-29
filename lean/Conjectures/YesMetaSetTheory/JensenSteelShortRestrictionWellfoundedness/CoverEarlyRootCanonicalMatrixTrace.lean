import Conjectures.YesMetaSetTheory.JensenSteelShortRestrictionWellfoundedness.CoverEarlyRootCanonicalWitnessAssignment
import Conjectures.YesMetaSetTheory.JensenSteelWitnessLocalizationAndSkolemHullImage.CoverEarlyRootBoundedMinimumReading

/-! # Claim 5.23：规范有界最小行的矩阵真值

真实有界最小式先给出一条最小记录。这里证明该记录的首分量就是选中值，
再把同一条记录中的有限真值证书解码为同一变量槽上的更新和矩阵真值。
证明不输入任意存在见证，也不把矩阵记录作为额外前提。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际有界最小值的首分量属于同一矩阵记录，并且就是该最小式的选中值。 -/
theoremₛ js_early_skolem_bounded_minimum_matrix_pack_l
    {A C L u a i s x : M.Domain}
    (minimum : js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
      (js_early_skolem_bounded_minimum_env A C L u a i) s x) :
    ∃ (w : M.Domain) (v : Fin 5 → M.Domain),
      M.mem w C ∧ M.mem x C ∧
      Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A C u a i s w ∧
      Rt_tuple_d v w ∧ v 0 = x := by
  have chosen :=
    (js_early_skolem_bounded_minimum_denote_l Z A C L u a i s x).mp minimum
  obtain_dep ⟨w, hw, pack, _least, first⟩ := chosen
  obtain_dep ⟨v, hv, tag, cut, cert⟩ := pack
  obtain_dep ⟨_t, _ht, _q, _hq, pair⟩ := first
  have tagCopy := tag
  obtain_dep ⟨_tail, head, _tailTag⟩ := tagCopy
  have candidate : v 0 = x := (kpair_injective_l M head pair).1
  have hxC : M.mem x C := by
    rw [← candidate]
    exact hv 0
  exact ⟨w, v, hw, hxC, ⟨v, hv, tag, cut, cert⟩, tag, candidate⟩

/-- 一条真实矩阵记录在其微层中给出同槽更新和同一程序行的真值。 -/
theoremₛ js_early_skolem_matrix_pack_slot_trace_l
    {ω A u a i s x ν Fₚ r : M.Domain}
    (v : Fin 5 → M.Domain)
    (hw : M.IsOmega ω) (hi : M.mem i ω)
    (formula : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a ν Fₚ r)
    (cut : Ra_cut_d A (v 1) (v 2))
    (cert : Ra_swc_d (ZF.modelsKP Z) (v 0) (v 1) (v 2) (v 3) (v 4) u a i s)
    (candidate : v 0 = x) :
    ∃ c E f g,
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c (v 1) (v 3) ∧
      M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω (v 1) ∧
      M.mem g E ∧
      Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f i x g ∧
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) (v 1) (v 3) E Fₚ ν r g := by
  obtain_dep ⟨_trU, hu, hx, rel, localTruth⟩ := cert
  have subDU : M.MemberSubset (v 2) (v 1) :=
    fun y hy => ((ra_cut_iff_l.mp cut) y).mp hy |>.1
  obtain_dep ⟨c, sp⟩ := rel.spred_l Z ⟨u, hu⟩ subDU
  have hm : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c (v 1) (v 3) := sp.1
  have hx' : M.mem x (v 1) := by
    simpa only [candidate] using hx
  have local' : Ra_fw_local_d (ZF.modelsKP Z) (v 4) (v 1) (v 3) u a i s x := by
    simpa only [candidate] using localTruth
  obtain_dep ⟨_n, f, g, _hn, sf, fill, upd, truth⟩ :=
    local'.witness_l Z hw hm hu hi hx'
  have ff := fill.function_l (kp_pair_l (ZF.modelsKP Z)) sf hu
  have gg := upd.function_l (kp_pair_l (ZF.modelsKP Z)) ff hi hx'
  obtainₛ E, hE := ⟪ω ⟶ (v 1)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have hg : M.mem g E := (hE g).mpr gg
  have trace : Ssat_d (kp_pair_l (ZF.modelsKP Z)) (v 1) (v 3) E Fₚ ν r g :=
    (satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hm formula hE).mp truth
  exact ⟨c, E, f, g, hm, hE, hg, upd, trace⟩

/-- 实际存在指令固定变量槽和程序行；规范有界最小值同时产出矩阵记录、
    选中值归属、同槽更新和该程序行的真值。 -/
theoremₛ js_early_skolem_bounded_minimum_matrix_trace_l
    {ω A C L u a i s x ν Fₚ r₀ o : M.Domain}
    (hw : M.IsOmega ω)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω ν Fₚ)
    (instruction : Rd_entry_d r₀ o Fₚ)
    (existsOp : Sop_d (kp_pair_l (ZF.modelsKP Z)) 3 o i s)
    (formula : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a ν Fₚ s)
    (minimum : js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
      (js_early_skolem_bounded_minimum_env A C L u a i) s x) :
    ∃ (w : M.Domain) (v : Fin 5 → M.Domain) (c E f g : M.Domain),
      M.mem w C ∧ M.mem x C ∧ M.mem s ν ∧
      Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A C u a i s w ∧
      Rt_tuple_d v w ∧ v 0 = x ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c (v 1) (v 3) ∧
      M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω (v 1) ∧
      M.mem g E ∧
      Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f i x g ∧
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) (v 1) (v 3) E Fₚ ν s g := by
  obtain_dep ⟨w, v, hwC, hxC, pack, tag, candidate⟩ :=
    js_early_skolem_bounded_minimum_matrix_pack_l Z minimum
  obtain_dep ⟨v', hv', tag', cut, cert⟩ := pack
  have same : v' = v := rt_tuple_inj_l tag' tag
  subst v'
  obtain_dep ⟨hi, bodyRef⟩ :=
    (program.2.2 r₀ o instruction).refs_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) existsOp
  have instructionMem := (program.2.1.2.2 r₀).mpr ⟨o, instruction⟩
  have bodyMem := program.2.1.1.transitive r₀ instructionMem s bodyRef
  obtain_dep ⟨c, E, f, g, hm, hE, hg, upd, trace⟩ :=
    js_early_skolem_matrix_pack_slot_trace_l Z (v := v) (x := x)
      hw hi formula cut cert candidate
  exact ⟨w, v, c, E, f, g, hwC, hxC, bodyMem,
    ⟨v, hv', tag', cut, cert⟩, tag, candidate, hm, hE, hg, upd, trace⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
