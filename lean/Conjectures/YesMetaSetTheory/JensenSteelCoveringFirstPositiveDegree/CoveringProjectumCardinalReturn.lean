import Conjectures.YesMetaSetTheory.JensenSteelCoveringDegreeBound.CoveringPrototypeDegree
import Conjectures.YesMetaSetTheory.JensenSteelShortExtenderCoverAndRepresentatives.PhalanxInternalSuccessorNumbering
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import Conjectures.YesMetaSetTheory.JensenSteelCoveringDegreeBound.ProjectumAmenableCardinal
import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.ProjectumSuccessorAmenability

/-! # 有限度的反射投射界

严格低于反射侧下一基数的投射，若大于临界点，便在反射模型内有一个
注入临界点的实际图。该图经共有层回到前一有限约化，与第一投射的基数性冲突。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_reflected_projectum_bound_l
    {ω κ c W R lam E μ τ V A a Y d P S p q : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ c W R)
    (next : Js_internal_cardinal_successor_d Z W κ lam)
    (oμ : M.IsOrdinal μ) (reflected : Ja_value_d E μ W) (acc : Ra_acceptable_d (ZF.modelsKP Z) E μ)
    (τμ : M.mem τ μ) (reflectedLow : Ja_value_d E τ V) (prototypeLow : Ja_value_d A τ V)
    (sharedHeight : Ra_height_d lam V)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a Y) (height : Ra_height_d p Y)
    (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y P S) (closed : Ra_closed_d P Y)
    (projectum : Ra_pr1_d (ZF.modelsKP Z) ω d Y q) (small : M.mem q lam)
    (bound : M.MemberSubset lam p) : M.MemberSubset q κ := by
  obtain_dep ⟨olam, κlam, lamW, cardinal, numbering⟩ :=
    js_phalanx_internal_successor_numbering_l Z source next
  have oκ := olam.mem κlam
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) projectum.1 oκ with eq | lt | κq
  · exact fun x hx => eq ▸ hx
  · exact oκ.transitive q lt
  · obtain_dep ⟨f, fW, inj⟩ := numbering q small
    have qY : M.MemberSubset q Y := fun x xq =>
      ((height x).mp (bound x (olam.transitive q small x xq))).1
    have lim := ja_pr1_limit_l Z source.omega oa level qY projectum
    have large := js_phalanx_no_small_injection_l Z source olam lamW cardinal q small
    obtain_dep ⟨b, B, bτ, _, low, lowHeight, descend⟩ :=
      js_phalanx_shared_layer_subsets_l Z source.omega oμ reflected acc τμ
        reflectedLow sharedHeight lamW lim small large
    have oτ := oμ.mem τμ
    have lowClosed := (ja_value_closed_l (ZF.models_kpi_l Z) (oτ.mem bτ) low).1
    have sub : M.MemberSubset f B := by
      intro z zf
      obtain_dep ⟨x, y, tag⟩ := inj.1.1.1 z zf
      have xy : Rd_entry_d x y f := ⟨z, tag, zf⟩
      have xB := ((lowHeight x).mp (inj.1.input_mem_of_pairMember xy)).1
      have yq := projectum.1.transitive κ κq y (inj.1.output_mem_of_pairMember xy)
      have yB := ((lowHeight y).mp yq).1
      exact lowClosed .opair x y x xB yB xB z (rd_opair_value_l Z.1 tag)
    have τa := ja_index_le_of_ordinals_l Z source.omega oτ oa prototypeLow level (fun x xV ox =>
      ((height x).mp (bound x ((sharedHeight x).mpr ⟨xV, ox⟩))).1)
    have fY := ja_value_mono_l (ZF.models_kpi_l Z) τa prototypeLow level f (descend f fW sub)
    exact (projectum.no_small_injection_of_cuts_l Z source.omega oa level pred
      (fun U hU _ D hD => closed.2 U hU D hD) κq fY inj).elim

/-- 在原表的有限最大度数上，下一投射等于下一基数，或者它严格低于下一基数
    且不超过临界点。当前投射严格大于临界点。非零度的主码取自原约化的前驱行。 -/
theoremₛ Js_cover_finite_projecta_d.reflected_degree_bound_l
    {ω κ c W R lam E μ τ V A a X F ν n : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ c W R)
    (next : Js_internal_cardinal_successor_d Z W κ lam)
    (oμ : M.IsOrdinal μ) (reflected : Ja_value_d E μ W) (acc : Ra_acceptable_d (ZF.modelsKP Z) E μ)
    (τμ : M.mem τ μ) (reflectedLow : Ja_value_d E τ V) (prototypeLow : Ja_value_d A τ V)
    (sharedHeight : Ra_height_d lam V)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a X)
    (data : Js_cover_finite_projecta_d Z ω A a X F)
    (degree : Js_cover_largest_degree_d ω F ν lam n) (finite : M.mem n ω)
    (masterClosed : ∀ {m p b d Y u b' Y' P e S}, M.SuccessorOf n m → Rd_entry_d n p F →
      Ra_r1_d (ZF.modelsKP Z) ω A b d Y p u b' Y' P e S → Ra_closed_d P Y') :
    ∃ j p q, M.SuccessorOf j n ∧ Rd_entry_d n p F ∧ Rd_entry_d j q F ∧
      M.mem lam p ∧ M.mem κ p ∧ (q = lam ∨ M.mem q lam ∧ M.MemberSubset q κ) := by
  rcases degree with ⟨eq, _⟩ | ⟨_, j, p, q, _, _, succ, row, nextRow, large, notLarge, _⟩
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) ω (eq ▸ finite)).elim
  obtain_dep ⟨olam, κlam, _, _, _⟩ := js_phalanx_internal_successor_numbering_l Z source next
  have op := data.ordinal n p row
  refine ⟨j, p, q, succ, row, nextRow, large, op.transitive lam large κ κlam, ?_⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (data.ordinal j q nextRow) olam with eq | small | tooLarge
  · exact Or.inl eq
  · refine Or.inr ⟨small, ?_⟩
    obtain_dep ⟨b, d, Y, P, S, u, reductLevel, reductHeight, pred, param, origin⟩ :=
      data.successor_reduct_l Z source.omega level succ row nextRow
    have support : M.IsOrdinal b ∧ Ra_closed_d P Y := by
      rcases origin with ⟨eq, cut⟩ | ⟨m, b₀, d₀, Y₀, u₀, prev, reduct⟩
      · subst b
        have same y (yY : M.mem y Y) : M.mem y A ↔ M.mem y P :=
          (((ra_cut_iff_l.mp cut) y).trans (and_iff_right yY)).symm
        exact ⟨oa, (ra_closed_congr_l (fun U hU y yU =>
          same y (ja_value_trans_l (ZF.models_kpi_l Z) reductLevel U hU y yU))).mp
            (ja_value_closed_l (ZF.models_kpi_l Z) oa reductLevel)⟩
      · exact ⟨reduct.index.1, masterClosed prev row reduct⟩
    exact js_cover_reflected_projectum_bound_l Z source next oμ reflected acc τμ
      reflectedLow prototypeLow sharedHeight support.1 reductLevel reductHeight pred support.2
      param.1 small (op.transitive lam large)
  · exact (notLarge tooLarge).elim

private theoremₛ js_cover_reduct_rows_agree_l
    {D n a b c d X Y A B R S : M.Domain}
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) D)
    (left : Js_cover_reduct_row_d D n a c) (right : Js_cover_reduct_row_d D n b d)
    (leftModel : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (rightModel : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S) :
    a = b ∧ c = d ∧ X = Y ∧ A = B ∧ R = S := by
  obtain ⟨r, nr, rp⟩ := left
  obtain ⟨s, ns, sp⟩ := right
  have rowEq := fn.2 n r s nr ns
  subst s
  obtain ⟨indexEq, modelEq⟩ := kpair_injective_l M rp sp
  subst b d
  obtain ⟨carrierEq, relationEq⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) leftModel.1 rightModel.1
  subst Y S
  have predicateEq : A = B := Z.1.eq_of_same_members A B fun x =>
    (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) leftModel x x).1.symm.trans (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) rightModel x x).1
  exact ⟨rfl, rfl, rfl, predicateEq, rfl⟩

/-- 同一张有限约化表的第一行由零行的原谓词结构产生。把可接受性沿零行的
    谓词迹运输后，原标准参数给出第一主码在实际第一约化载体中的截口。 -/
private theoremₛ js_cover_first_reduct_amenable_l
    {ω A a X F z n j p q : M.Domain}
    (data : Js_cover_finite_projecta_d Z ω A a X F) (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a X) (acc : Ra_acceptable_d (ZF.modelsKP Z) A a)
    (empty : ∀ x, ¬ M.mem x z) (first : M.SuccessorOf n z) (succ : M.SuccessorOf j n)
    (row : Rd_entry_d n p F) (nextRow : Rd_entry_d j q F) :
    ∃ b d Y P S u, M.IsOrdinal b ∧ Ja_value_d A b Y ∧ Ra_height_d p Y ∧
      Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y P S ∧ Ra_p1_d (ZF.modelsKP Z) ω d Y q u ∧ Ra_closed_d P Y := by
  obtain_dep ⟨D, trace, base, steps⟩ := data.reducts
  have zw := Structure.IsOmega.empty_mem_l Z.1 hw empty
  obtain_dep ⟨c, B, R, baseRow, baseModel, cut⟩ := base z zw empty
  obtain_dep ⟨a₀, c₀, C, Q, T, b, d, Y, P, S, v, srcRow, firstRow, srcModel, param, reduct⟩ :=
    steps z n p first row
  obtain ⟨indexEq, codeEq, carrierEq, predEq, relEq⟩ :=
    js_cover_reduct_rows_agree_l Z trace.2.1 srcRow baseRow srcModel baseModel
  subst a₀ c₀ C Q T
  have same x (xX : M.mem x X) : M.mem x A ↔ M.mem x B :=
    (((ra_cut_iff_l.mp cut) x).trans (and_iff_right xX)).symm
  have sourceLevel := ja_value_congr_l (ZF.models_kpi_l Z) oa level same
  have sourceAcc := acc.congr_l Z oa level same
  have targetLevel := ja_value_congr_l (ZF.models_kpi_l Z) reduct.index.1 reduct.level
    (fun x xY => same x (reduct.initial x xY))
  have sourceReduct : Ra_r1_d (ZF.modelsKP Z) ω B a c X p v b Y P d S :=
    ⟨reduct.index, reduct.initial, targetLevel, reduct.height, reduct.code, reduct.model⟩
  have vX : M.mem v X := param.2.1.2.2.elim (fun _ witness => witness.2.1)
  have closed := sourceReduct.master_amenable_l Z hw oa sourceLevel baseModel param.1 sourceAcc vX
  obtain_dep ⟨b', d', Y', P', S', _, _, _, _, _, u, prevRow, _, nextModel, nextParam, _⟩ :=
    steps n j q succ nextRow
  obtain ⟨indexEq', codeEq', carrierEq', predEq', relEq'⟩ :=
    js_cover_reduct_rows_agree_l Z trace.2.1 prevRow firstRow nextModel reduct.model
  subst b' d' Y' P' S'
  exact ⟨b, d, Y, P, S, u, reduct.index.1, reduct.level, reduct.height, reduct.model, nextParam, closed⟩

/-- Claim 5.9(1) 的第一正度。若原原型层可接受，则严格分支所需的主码
    截口封闭性来自原约化表的零行和第一行。 -/
theoremₛ Js_cover_finite_projecta_d.reflected_first_degree_bound_l
    {ω κ c W R lam E μ τ V A a X F ν n : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ c W R)
    (next : Js_internal_cardinal_successor_d Z W κ lam)
    (oμ : M.IsOrdinal μ) (reflected : Ja_value_d E μ W) (acc : Ra_acceptable_d (ZF.modelsKP Z) E μ)
    (τμ : M.mem τ μ) (reflectedLow : Ja_value_d E τ V) (prototypeLow : Ja_value_d A τ V)
    (sharedHeight : Ra_height_d lam V)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a X) (prototypeAcc : Ra_acceptable_d (ZF.modelsKP Z) A a)
    (data : Js_cover_finite_projecta_d Z ω A a X F)
    (degree : Js_cover_largest_degree_d ω F ν lam n) (one : M.IsOrdinalOne n) :
    ∃ j p q, M.SuccessorOf j n ∧ Rd_entry_d n p F ∧ Rd_entry_d j q F ∧
      M.mem lam p ∧ M.mem κ p ∧ (q = lam ∨ M.mem q lam ∧ M.MemberSubset q κ) := by
  let hw := source.omega
  obtain_dep ⟨z, empty, first⟩ := one
  rcases degree with ⟨eq, _⟩ | ⟨_, j, p, q, _, _, succ, row, nextRow, large, notLarge, _⟩
  · obtain_dep ⟨m, step, mw⟩ := hw.1.2 z (Structure.IsOmega.empty_mem_l Z.1 hw empty)
    have nw : M.mem n ω := Structure.SuccessorOf.eq Z.1 step first ▸ mw
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) ω (eq ▸ nw)).elim
  obtain_dep ⟨olam, κlam, _, _, _⟩ := js_phalanx_internal_successor_numbering_l Z source next
  have op := data.ordinal n p row
  refine ⟨j, p, q, succ, row, nextRow, large, op.transitive lam large κ κlam, ?_⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (data.ordinal j q nextRow) olam with eq | small | tooLarge
  · exact Or.inl eq
  · obtain_dep ⟨b, d, Y, P, S, u, ob, reductLevel, reductHeight, pred, param, closed⟩ :=
      js_cover_first_reduct_amenable_l Z data hw oa level prototypeAcc empty first succ row nextRow
    exact Or.inr ⟨small, js_cover_reflected_projectum_bound_l Z source next oμ reflected acc τμ
      reflectedLow prototypeLow sharedHeight ob reductLevel reductHeight pred closed
      param.1 small (op.transitive lam large)⟩
  · exact (notLarge tooLarge).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
