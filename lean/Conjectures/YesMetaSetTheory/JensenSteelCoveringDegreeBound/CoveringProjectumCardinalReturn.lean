import Conjectures.YesMetaSetTheory.JensenSteelCoveringDegreeBound.CoveringPrototypeDegree
import Conjectures.YesMetaSetTheory.JensenSteelShortExtenderCoverAndRepresentatives.PhalanxInternalSuccessorNumbering
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import Conjectures.YesMetaSetTheory.JensenSteelCoveringDegreeBound.ProjectumAmenableCardinal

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

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
