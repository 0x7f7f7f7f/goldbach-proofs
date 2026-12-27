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

/-- 两条相邻的原投射行夹住临界点。反单调性使前一行给出有限最大许可度数。 -/
private theoremₛ js_cover_degree_of_projectum_bracket_l
    {ω A a X F ν κ n j p q : M.Domain}
    (hw : M.IsOmega ω) (level : Ja_value_d A a X)
    (data : Js_cover_finite_projecta_d Z ω A a X F)
    (lowest : Js_cover_omega_projectum_d ω F ν)
    (succ : M.SuccessorOf j n) (row : Rd_entry_d n p F) (nextRow : Rd_entry_d j q F)
    (large : M.mem κ p) (small : M.MemberSubset q κ) :
    Js_cover_largest_degree_d ω F ν κ n := by
  have nw := (data.graph.2.2 n).mpr ⟨p, row⟩
  have jw := (data.graph.2.2 j).mpr ⟨q, nextRow⟩
  have notLarge : ¬ M.mem κ q := fun h => KP.mem_irrefl_d (ZF.modelsKP Z) κ (small κ h)
  have notOmega : ¬ M.mem κ ν := fun h => notLarge (lowest.2 j q nextRow κ h)
  refine Or.inr ⟨notOmega, j, p, q, nw, jw, succ, row, nextRow, large, notLarge, ?_⟩
  intro i ρ ni iρ high
  have iw := (data.graph.2.2 i).mpr ⟨ρ, iρ⟩
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ow.mem iw) (ow.mem jw) with eq | lt | gt
  · subst i
    exact notLarge (data.graph.2.1.2 j ρ q iρ nextRow ▸ high)
  · rcases (succ i).mp lt with earlier | same
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) n ((ow.mem nw).transitive i earlier n ni)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) n (Z.1.eq_of_same_members i n same ▸ ni)
  · exact notLarge (data.antitone_l Z hw level j i q ρ gt nextRow iρ κ high)

private theoremₛ js_cover_projectum_le_height_l
    {ω A a X F lam i ρ : M.Domain}
    (data : Js_cover_finite_projecta_d Z ω A a X F) (hw : M.IsOmega ω)
    (level : Ja_value_d A a X) (height : Ra_height_d lam X)
    (row : Rd_entry_d i ρ F) : M.MemberSubset ρ lam := by
  obtain_dep ⟨z, empty, zw⟩ := hw.1.1
  obtain_dep ⟨p, zeroRow⟩ := (data.graph.2.2 z).mp zw
  have same := Z.1.eq_of_same_members p lam fun x =>
    ((data.zero z p empty zeroRow) x).trans (height x).symm
  subst p
  have iw := (data.graph.2.2 i).mpr ⟨ρ, row⟩
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ow.mem zw) (ow.mem iw) with eq | zi | iz
  · subst i
    have q := data.graph.2.1.2 z ρ lam row zeroRow
    exact fun x hx => q ▸ hx
  · exact data.antitone_l Z hw level z i lam ρ zi zeroRow row
  · exact (empty i iz).elim

/-- 当原型高度就是 λ 时，每条有限投射行和极限投射都不超过 λ。
    这给出该活动端点上严格 λ 度数条件的确切范围。 -/
theoremₛ Js_cover_finite_projecta_d.no_strict_degree_at_height_l
    {ω A a X F ν lam n : M.Domain}
    (data : Js_cover_finite_projecta_d Z ω A a X F) (hw : M.IsOmega ω)
    (level : Ja_value_d A a X) (height : Ra_height_d lam X)
    (lowest : Js_cover_omega_projectum_d ω F ν) :
    ¬ Js_cover_largest_degree_d ω F ν lam n := by
  have bound {i ρ : M.Domain} (row : Rd_entry_d i ρ F) : M.MemberSubset ρ lam :=
    js_cover_projectum_le_height_l Z data hw level height row
  rintro (⟨_, high⟩ | ⟨_, j, p, q, _, _, _, row, _, high, _, _⟩)
  · obtain_dep ⟨i, _, row⟩ := lowest.1
    exact KP.mem_irrefl_d (ZF.modelsKP Z) lam (bound row lam high)
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) lam (bound row lam high)

/-- 当第二投射已经低于 λ 时，原表中首次严格低于 λ 的行给出临界点 κ
    的有限施加度数。允许前一投射恰等于 λ，且在等高时识别实际约化载体。
    零度使用原谓词截口，第一度使用原零行产生的第一主码。 -/
theoremₛ Js_cover_finite_projecta_d.reflected_application_degree_first_two_l
    {ω κ c W R lam E μ τ V A a X F ν one two r : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ c W R)
    (next : Js_internal_cardinal_successor_d Z W κ lam)
    (oμ : M.IsOrdinal μ) (reflected : Ja_value_d E μ W) (acc : Ra_acceptable_d (ZF.modelsKP Z) E μ)
    (τμ : M.mem τ μ) (reflectedLow : Ja_value_d E τ V) (prototypeLow : Ja_value_d A τ V)
    (sharedHeight : Ra_height_d lam V) (indexBound : M.MemberSubset τ a)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a X) (prototypeAcc : Ra_acceptable_d (ZF.modelsKP Z) A a)
    (data : Js_cover_finite_projecta_d Z ω A a X F)
    (lowest : Js_cover_omega_projectum_d ω F ν)
    (first : M.IsOrdinalOne one) (second : M.SuccessorOf two one)
    (secondRow : Rd_entry_d two r F) (secondLow : M.mem r lam) :
    ∃ n j p q, (M.SuccessorOf one n ∨ n = one) ∧ M.SuccessorOf j n ∧
      Rd_entry_d n p F ∧ Rd_entry_d j q F ∧ M.MemberSubset lam p ∧
      M.mem q lam ∧ M.MemberSubset q κ ∧ Js_cover_largest_degree_d ω F ν κ n ∧
      ∃ b d Y P S u, Ja_value_d A b Y ∧ Ra_height_d p Y ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y P S ∧
        Ra_p1_d (ZF.modelsKP Z) ω d Y q u ∧ Ra_closed_d P Y ∧ (p = lam → b = τ ∧ Y = V) ∧
        (Ra_height_d lam X → p = lam ∧ b = τ ∧ Y = V ∧
          ∀ k, ¬ Js_cover_largest_degree_d ω F ν lam k) := by
  let hw := source.omega
  obtain_dep ⟨olam, κlam, _, _, _⟩ := js_phalanx_internal_successor_numbering_l Z source next
  have oτ := oμ.mem τμ
  obtain_dep ⟨z, empty, firstStep⟩ := first
  have zw := Structure.IsOmega.empty_mem_l Z.1 hw empty
  have tw := (data.graph.2.2 two).mpr ⟨r, secondRow⟩
  have nw := hw.transitive (ZF.modelsKP Z) two tw one second.predecessor_mem
  obtain_dep ⟨p₀, zeroRow⟩ := (data.graph.2.2 z).mp zw
  obtain_dep ⟨p₁, firstRow⟩ := (data.graph.2.2 one).mp nw
  have zeroHeight := data.zero z p₀ empty zeroRow
  have baseBound : M.MemberSubset lam p₀ := fun x hx =>
    (zeroHeight x).mpr ⟨ja_value_mono_l (ZF.models_kpi_l Z) indexBound prototypeLow level x ((sharedHeight x).mp hx).1,
      olam.mem hx⟩
  suffices existsStage : ∃ n j p q b d Y P S u, (M.SuccessorOf one n ∨ n = one) ∧
      M.SuccessorOf j n ∧ Rd_entry_d n p F ∧ Rd_entry_d j q F ∧ M.MemberSubset lam p ∧
      M.mem q lam ∧ M.IsOrdinal b ∧ Ja_value_d A b Y ∧ Ra_height_d p Y ∧
      Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y P S ∧ Ra_p1_d (ZF.modelsKP Z) ω d Y q u ∧ Ra_closed_d P Y by
    obtain_dep ⟨n, j, p, q, b, d, Y, P, S, u, which, succ, row, later, bound, small, ob,
      currentLevel, currentHeight, pred, param, closed⟩ := existsStage
    have low := js_cover_reflected_projectum_bound_l Z source next oμ reflected acc τμ
      reflectedLow prototypeLow sharedHeight ob currentLevel currentHeight pred closed param.1 small bound
    have degree := js_cover_degree_of_projectum_bracket_l Z hw level data lowest succ row later (bound κ κlam) low
    have sameLayer (eq : p = lam) : b = τ ∧ Y = V := by
      have height : Ra_height_d lam Y := eq ▸ currentHeight
      have bτ := ja_index_le_of_ordinals_l Z hw ob oτ currentLevel prototypeLow
        (fun x xY ox => ((sharedHeight x).mp ((height x).mpr ⟨xY, ox⟩)).1)
      have τb := ja_index_le_of_ordinals_l Z hw oτ ob prototypeLow currentLevel
        (fun x xV ox => ((height x).mp ((sharedHeight x).mpr ⟨xV, ox⟩)).1)
      have indexEq := Z.1.eq_of_same_members b τ fun x => ⟨bτ x, τb x⟩
      exact ⟨indexEq, ja_value_unique_l (ZF.models_kpi_l Z) (indexEq ▸ currentLevel) prototypeLow⟩
    refine ⟨n, j, p, q, which, succ, row, later, bound, small, low, degree,
      b, d, Y, P, S, u, currentLevel, currentHeight, pred, param, closed, sameLayer, ?_⟩
    intro activeHeight
    have upper := js_cover_projectum_le_height_l Z data hw level activeHeight row
    have eq := Z.1.eq_of_same_members p lam fun x => ⟨upper x, bound x⟩
    obtain ⟨indexEq, carrierEq⟩ := sameLayer eq
    exact ⟨eq, indexEq, carrierEq, fun k =>
      data.no_strict_degree_at_height_l (n := k) Z hw level activeHeight lowest⟩
  by_cases down : M.mem p₁ lam
  · obtain_dep ⟨b, d, Y, P, S, u, currentLevel, height, pred, param, origin⟩ :=
      data.successor_reduct_l Z hw level firstStep zeroRow firstRow
    rcases origin with ⟨eq, cut⟩ | ⟨m, a₀, d₀, Y₀, u₀, prev, reduct⟩
    · subst b
      have same y (yY : M.mem y Y) : M.mem y A ↔ M.mem y P :=
        (((ra_cut_iff_l.mp cut) y).trans (and_iff_right yY)).symm
      have closed := (ra_closed_congr_l (fun U hU y yU =>
        same y (ja_value_trans_l (ZF.models_kpi_l Z) currentLevel U hU y yU))).mp (ja_value_closed_l (ZF.models_kpi_l Z) oa currentLevel)
      exact ⟨z, one, p₀, p₁, a, d, Y, P, S, u, Or.inl firstStep, firstStep, zeroRow, firstRow, baseBound,
        down, oa, currentLevel, height, pred, param, closed⟩
    · exact (empty m prev.predecessor_mem).elim
  · have bound : M.MemberSubset lam p₁ := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) olam (data.ordinal one p₁ firstRow) with eq | lt | gt
      · exact fun x h => eq ▸ h
      · exact (data.ordinal one p₁ firstRow).transitive lam lt
      · exact (down gt).elim
    obtain_dep ⟨b, d, Y, P, S, u, ob, currentLevel, height, pred, param, closed⟩ :=
      js_cover_first_reduct_amenable_l Z data hw oa level prototypeAcc empty firstStep second firstRow secondRow
    exact ⟨one, two, p₁, r, b, d, Y, P, S, u, Or.inr rfl, second, firstRow, secondRow, bound,
      secondLow, ob, currentLevel, height, pred, param, closed⟩


private set_predicate Js_cover_strict_projectum_row_d / js_cover_strict_projectum_row_m (F lam j) in M :=
  ⟪∃ q ∈ lam, rd_entry0_sat_l(j, q, F)⟫

private theoremₛ js_cover_first_strict_projectum_l
    {ω A a X F ν lam : M.Domain}
    (data : Js_cover_finite_projecta_d Z ω A a X F) (hw : M.IsOmega ω)
    (lowest : Js_cover_omega_projectum_d ω F ν) (olam : M.IsOrdinal lam) (low : M.mem ν lam)
    (zeroBound : ∀ z p, (∀ x, ¬ M.mem x z) → Rd_entry_d z p F → M.MemberSubset lam p) :
    ∃ n j p q, M.mem n ω ∧ M.SuccessorOf j n ∧ Rd_entry_d n p F ∧ Rd_entry_d j q F ∧
      M.mem q lam ∧ ∀ i ρ, M.mem i j → Rd_entry_d i ρ F → M.MemberSubset lam ρ := by
  obtainₛ D, read := ⟪i ∈ ω | Js_cover_strict_projectum_row_d(F, lam, i)⟫
  obtain_dep ⟨k, kw, first⟩ := lowest.1
  obtain_dep ⟨j, jD, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨k, (read k).mpr ⟨kw, ν, low, first⟩⟩
  obtain_dep ⟨jw, q, qlam, later⟩ := (read j).mp jD
  have nonempty : ∃ x, M.mem x j := by
    apply Classical.byContradiction
    intro empty
    exact KP.mem_irrefl_d (ZF.modelsKP Z) q (zeroBound j q (fun x xj => empty ⟨x, xj⟩) later q qlam)
  obtain_dep ⟨n, nw, succ⟩ := hw.exists_predecessor_of_mem_of_nonempty Z jw nonempty
  obtain_dep ⟨p, earlier⟩ := (data.graph.2.2 n).mp nw
  refine ⟨n, j, p, q, nw, succ, earlier, later, qlam, ?_⟩
  intro i ρ ij row
  have oi := data.ordinal i ρ row
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) olam oi with eq | lt | gt
  · exact fun x hx => eq ▸ hx
  · exact oi.transitive lam lt
  · have iw := (data.graph.2.2 i).mpr ⟨ρ, row⟩
    exact (minimal i ((read i).mpr ⟨iw, ρ, gt, row⟩) ij).elim

/-- 同一原型的有限施加度数保留相邻投射、前一约化和实际标准参数。
    有限度按临界点计，严格下一基数度数由上方投射与下一基数的关系读出。 -/
structure Js_cover_finite_application_d (ω A X F ν κ lam τ V n : M.Domain) : Prop where
  finite : M.mem n ω
  degree : Js_cover_largest_degree_d ω F ν κ n
  reduct : ∃ j p q b d Y P S u, M.SuccessorOf j n ∧
    Rd_entry_d n p F ∧ Rd_entry_d j q F ∧ M.MemberSubset lam p ∧
    M.mem q lam ∧ M.MemberSubset q κ ∧ Ja_value_d A b Y ∧ Ra_height_d p Y ∧
    Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y P S ∧ Ra_p1_d (ZF.modelsKP Z) ω d Y q u ∧ Ra_closed_d P Y ∧
    (∀ i ρ, M.mem i j → Rd_entry_d i ρ F → M.MemberSubset lam ρ) ∧
    (M.mem lam p ↔ Js_cover_largest_degree_d ω F ν lam n) ∧
    (p = lam → b = τ ∧ Y = V) ∧
    (Ra_height_d lam X → p = lam ∧ b = τ ∧ Y = V ∧
      ∀ k, ¬ Js_cover_largest_degree_d ω F ν lam k)

/-- Jensen–Steel 5.9 的有限施加界。极限投射低于 λ 时，在原表分离取出
    首个投射严格低于 λ 的行。零度使用原谓词迹，第一度使用原型可接受性，
    更高正度在选中的实际主码约化上使用截口封闭性。 -/
theoremₛ Js_cover_finite_projecta_d.reflected_application_degree_l
    {ω κ c W R lam E μ τ V A a X F ν : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ c W R)
    (next : Js_internal_cardinal_successor_d Z W κ lam)
    (oμ : M.IsOrdinal μ) (reflected : Ja_value_d E μ W) (acc : Ra_acceptable_d (ZF.modelsKP Z) E μ)
    (τμ : M.mem τ μ) (reflectedLow : Ja_value_d E τ V) (prototypeLow : Ja_value_d A τ V)
    (sharedHeight : Ra_height_d lam V) (indexBound : M.MemberSubset τ a)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a X) (prototypeAcc : Ra_acceptable_d (ZF.modelsKP Z) A a)
    (data : Js_cover_finite_projecta_d Z ω A a X F)
    (lowest : Js_cover_omega_projectum_d ω F ν) (low : M.mem ν lam)
    (masterClosed : ∀ {m n p b d Y u b' Y' P e S}, M.SuccessorOf n m →
      (∃ x, M.mem x m) → Rd_entry_d n p F → Ra_r1_d (ZF.modelsKP Z) ω A b d Y p u b' Y' P e S →
      Ra_closed_d P Y') :
    ∃ n, Js_cover_finite_application_d Z ω A X F ν κ lam τ V n := by
  let hw := source.omega
  obtain_dep ⟨olam, κlam, _, _, _⟩ := js_phalanx_internal_successor_numbering_l Z source next
  have zeroBound z p (empty : ∀ x, ¬ M.mem x z) (row : Rd_entry_d z p F) :
      M.MemberSubset lam p := by
    intro x hx
    have xX := ja_value_mono_l (ZF.models_kpi_l Z) indexBound prototypeLow level x ((sharedHeight x).mp hx).1
    exact ((data.zero z p empty row) x).mpr ⟨xX, olam.mem hx⟩
  obtain_dep ⟨n, j, p, q, nw, succ, earlier, later, qlam, before⟩ :=
    js_cover_first_strict_projectum_l Z data hw lowest olam low zeroBound
  have bound := before n p succ.predecessor_mem earlier
  have current : ∃ b d Y P S u, M.IsOrdinal b ∧ Ja_value_d A b Y ∧ Ra_height_d p Y ∧
      Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y P S ∧ Ra_p1_d (ZF.modelsKP Z) ω d Y q u ∧ Ra_closed_d P Y := by
    obtain_dep ⟨b, d, Y, P, S, u, currentLevel, height, pred, param, origin⟩ :=
      data.successor_reduct_l Z hw level succ earlier later
    rcases origin with ⟨eq, cut⟩ | ⟨m, _, _, _, _, prev, reduct⟩
    · subst b
      have same y (yY : M.mem y Y) : M.mem y A ↔ M.mem y P :=
        (((ra_cut_iff_l.mp cut) y).trans (and_iff_right yY)).symm
      have closed := (ra_closed_congr_l (fun U hU y yU =>
        same y (ja_value_trans_l (ZF.models_kpi_l Z) currentLevel U hU y yU))).mp (ja_value_closed_l (ZF.models_kpi_l Z) oa currentLevel)
      exact ⟨a, d, Y, P, S, u, oa, currentLevel, height, pred, param, closed⟩
    · by_cases nonempty : ∃ x, M.mem x m
      · exact ⟨b, d, Y, P, S, u, reduct.index.1, currentLevel, height, pred, param,
          masterClosed prev nonempty earlier reduct⟩
      · have empty : ∀ x, ¬ M.mem x m := fun x xm => nonempty ⟨x, xm⟩
        exact js_cover_first_reduct_amenable_l Z data hw oa level prototypeAcc empty prev succ earlier later
  obtain_dep ⟨b, d, Y, P, S, u, ob, currentLevel, height, pred, param, closed⟩ := current
  have qκ := js_cover_reflected_projectum_bound_l Z source next oμ reflected acc τμ
    reflectedLow prototypeLow sharedHeight ob currentLevel height pred closed param.1 qlam bound
  have degree := js_cover_degree_of_projectum_bracket_l Z hw level data lowest succ earlier later
    (bound κ κlam) qκ
  have strict : M.mem lam p ↔ Js_cover_largest_degree_d ω F ν lam n := by
    constructor
    · intro high
      exact js_cover_degree_of_projectum_bracket_l Z hw level data lowest succ earlier later high
        (olam.transitive q qlam)
    · rintro (⟨eq, _⟩ | ⟨_, j', p', q', _, _, _, row, _, high, _, _⟩)
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) ω (eq ▸ nw)).elim
      · exact data.graph.2.1.2 n p' p row earlier ▸ high
  have sameLayer (eq : p = lam) : b = τ ∧ Y = V := by
    have equalHeight : Ra_height_d lam Y := eq ▸ height
    have oτ := oμ.mem τμ
    have bτ := ja_index_le_of_ordinals_l Z hw ob oτ currentLevel prototypeLow
      (fun x xY ox => ((sharedHeight x).mp ((equalHeight x).mpr ⟨xY, ox⟩)).1)
    have τb := ja_index_le_of_ordinals_l Z hw oτ ob prototypeLow currentLevel
      (fun x xV ox => ((equalHeight x).mp ((sharedHeight x).mpr ⟨xV, ox⟩)).1)
    have indexEq := Z.1.eq_of_same_members b τ fun x => ⟨bτ x, τb x⟩
    exact ⟨indexEq, ja_value_unique_l (ZF.models_kpi_l Z) (indexEq ▸ currentLevel) prototypeLow⟩
  refine ⟨n, nw, degree, j, p, q, b, d, Y, P, S, u, succ, earlier, later, bound, qlam, qκ,
    currentLevel, height, pred, param, closed, before, strict, sameLayer, ?_⟩
  intro activeHeight
  have upper := js_cover_projectum_le_height_l Z data hw level activeHeight earlier
  have eq := Z.1.eq_of_same_members p lam fun x => ⟨upper x, bound x⟩
  obtain ⟨indexEq, carrierEq⟩ := sameLayer eq
  exact ⟨eq, indexEq, carrierEq, fun k =>
    data.no_strict_degree_at_height_l (n := k) Z hw level activeHeight lowest⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
