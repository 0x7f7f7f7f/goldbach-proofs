import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableSavedActiveRow.CoverPositiveDegreeSupport
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct

/-! # 正度施加的实际主码真值集

Jensen–Steel 5.16，MSS 3.17。用实际主码计算投影以内的有限支撑查询。
先取主码在编号列的截面，再沿低层中的支撑编号回拉。这也适用于上一层
的 Skolem 图只存在于背景中的情形。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_positive_master_test_l
    {ω A α c C ρ p β Y Q d S κ a l F r m s : M.Domain}
    (hw : M.IsOmega ω)
    (stage : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β Y Q d S)
    (closed : Ra_closed_d Q Y) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (κρ : M.mem κ ρ) (lim : M.IsLimitOrdinal κ)
    (formula : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r)
    {j : M.Domain} (jw : M.mem j ω) (mw : M.mem m ω)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s m ρ) :
    ∃ E, M.mem E Y ∧ ∀ x, M.mem x E ↔ M.mem x κ ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C p a j s x := by
  have low x (hx : M.mem x ρ) := ((stage.height x).mp hx).1
  have κY := low κ κρ
  obtain_dep ⟨z, num⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw formula.1
  have zw := sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw num
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  obtain_dep ⟨k, idx⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ow.mem zw) (ow.mem jw)
  have kw := oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw zw jw idx
  have kY := low k (projectum.1.transitive κ κρ k (ra_limit_omega_l Z hw lim k kw))
  have sY := rd_finite_seq_mem_l Z hw closed.1 κY mw (fn.mono_target_l (kp_pair_l (ZF.modelsKP Z)) low)
  obtain_dep ⟨t, kt⟩ := (kp_pair_l (ZF.modelsKP Z)).total k s
  have tY := closed.1 .opair k s k kY sY kY t (rd_opair_value_l Z.1 kt)
  obtain_dep ⟨U, uY, single⟩ := closed.1.exists_l (ZF.modelsKP Z) .pair tY tY tY
  obtain_dep ⟨W, wY, box⟩ := closed.1.exists_l (ZF.modelsKP Z) .prod κY uY κY
  obtain_dep ⟨V, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) Q W
  have vY := closed.2 W wY V cut
  obtain_dep ⟨E, eY, fiber⟩ := closed.1.exists_l (ZF.modelsKP Z) .fiber vY tY vY
  refine ⟨E, eY, fun x => (fiber x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨q, tag, qV⟩
    obtain ⟨qW, qQ⟩ := (ra_cut_iff_l.mp cut q).mp qV
    obtain_dep ⟨y, u, yκ, _, tag'⟩ := (box q).mp qW
    have same := (kpair_injective_l M tag' tag).1
    exact ⟨same ▸ yκ, ((stage.code.section_l Z hw kt mw fn jw idx num formula).mp ⟨q, tag, qQ⟩).2⟩
  · rintro ⟨xκ, yes⟩
    have xρ := projectum.1.transitive κ κρ x xκ
    obtain_dep ⟨q, tag, qQ⟩ := (stage.code.section_l Z hw kt mw fn jw idx num formula).mpr ⟨xρ, yes⟩
    exact ⟨q, tag, (ra_cut_iff_l.mp cut q).mpr ⟨(box q).mpr
      ⟨x, t, xκ, (single t).mpr (Or.inl rfl), tag⟩, qQ⟩⟩

/-- 一张层内编号同时承载同一正度约化上的所有规范 Σ₁ 查询。
    结果是原有限幂的实际子集，且属于解释主码的约化层。 -/
theoremₛ Ra_r1_d.cover_positive_support_tests_l
    {ω A α c C ρ p β Y Q d S κ n D : M.Domain}
    (hw : M.IsOmega ω)
    (stage : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β Y Q d S)
    (closed : Ra_closed_d Q Y) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (κρ : M.mem κ ρ) (lim : M.IsLimitOrdinal κ)
    (nw : M.mem n ω) (space : Ep_space_d κ n D) :
    ∃ e, M.mem D Y ∧ M.mem e Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D κ ∧
      ∀ a l F r j m s, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a l F r → M.mem j ω → M.mem m ω →
        M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s m ρ →
        ∃ T, M.mem T Y ∧ ∀ x, M.mem x T ↔ M.mem x D ∧
          ∃ z, Rd_entry_d x z e ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C p a j s z := by
  obtain_dep ⟨dY, e, eY, index⟩ := js_cover_positive_support_index_l Z hw stage.index.1 stage.level
    ((stage.height κ).mp κρ).1 lim nw space
  refine ⟨e, dY, eY, index, ?_⟩
  intro a l F r j m s formula jw mw fn
  obtain_dep ⟨E, eLow, ordinalRead⟩ := js_cover_positive_master_test_l Z hw stage closed projectum
    κρ lim formula jw mw fn
  let χ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let η : Env M 2 := ⟨Fin.cases E (fun _ => e), fun _ => e⟩
  have entry x : χ.toUnarySchema.denote η x ↔ ∃ z, M.mem z E ∧ Rd_entry_d x z e := by
    simp only [χ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1] <;> rfl
  obtain_dep ⟨T, tY, read⟩ := ja_separation_l Z stage.index.1 stage.level dY χ η
    (Fin.cases eLow (fun _ => eY))
  refine ⟨T, tY, fun x => (read x).trans (and_congr_right fun _ => (entry x).trans ⟨?_, ?_⟩)⟩
  · rintro ⟨z, ez, xz⟩
    exact ⟨z, xz, ((ordinalRead z).mp ez).2⟩
  · rintro ⟨z, xz, yes⟩
    exact ⟨z, (ordinalRead z).mpr ⟨index.1.output_mem_of_pairMember xz, yes⟩, xz⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
