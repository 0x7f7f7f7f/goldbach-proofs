import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxPrefixStabilityMeasure
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxReturnOriginalMeasureFragment.PhalanxInternalSuccessorNumbering
import Conjectures.YesMetaSetTheory.JensenSteelReturnedMeasureTestsAndCover.PhalanxMeasureHereditaryCover

/-! # 共同索引层上的后继基数与有限幂

Jensen–Steel 4.8 的测度回返使用早节点的 `κ⁺` 和实际共同层的高度。
晚节点缩小 `κ⁺` 的双射若存在，其图逐项都属于更低层，因而沿共同层下降。
把早节点对较小序数的原编号送往晚节点后，同一个序数仍为晚节点的 `κ⁺`。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_phalanx_late_successor_from_numbering_l
    {ω κ J Y S δ : M.Domain} (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J Y S)
    (oδ : M.IsOrdinal δ) (κδ : M.mem κ δ) (δY : M.mem δ Y)
    (cardinal : ∀ ζ f, M.mem ζ δ → M.mem f Y → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ δ)
    (small : ∀ ζ, M.mem ζ δ → ∃ q, M.mem q Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q ζ κ) :
    Js_internal_cardinal_successor_d Z Y κ δ := by
  let ne : Nonempty {x // M.mem x Y} := ⟨⟨κ, source.cardinal_mem⟩⟩
  let N := rt_model_l Y ne
  have pairs := (source.algebra_l (ZF.modelsKP Z)).pair
  let J₀ := rt_pair_l source.transitive ne Z.1 pairs
  let a : N.Domain := ⟨κ, source.cardinal_mem⟩
  let b : N.Domain := ⟨δ, δY⟩
  have readBijection (f v w : N.Domain) : N.IsSetBijectionFromTo J₀ f v w ↔
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f.val v.val w.val :=
    rt_bijection_l source.transitive ne Z.1 (KP.exists_pair (ZF.modelsKP Z)) pairs f v w
  have card : N.IsCardinal J₀ b := by
    refine ⟨rt_ordinal_l source.transitive ne b oδ, ?_⟩
    rintro v vb ⟨f, bij⟩
    exact cardinal v.val f.val vb f.property ((readBijection f v b).mp bij)
  refine ⟨source.transitive, pairs, source.cardinal_mem, δY, ?_⟩
  change N.IsCardinalSuccessor J₀ b a
  refine ⟨card, κδ, ?_⟩
  intro v cv kv
  have ov := (rt_ordinal_iff_l source.transitive ne (ZF.modelsKP Z) v).mp cv.1
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oδ ov with eq | lt | gt
  · exact Or.inl (Subtype.ext eq)
  · exact Or.inr lt
  · obtain_dep ⟨g, gY, inj⟩ := small v.val gt
    obtain_dep ⟨_, model⟩ := source.code
    obtain_dep ⟨e, eY, ident, diag⟩ :=
      sc_identity_l Z source.omega source.transitive model source.theory source.cardinal_mem
    have incl : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e κ v.val :=
      ⟨fn0_function_l (ZF.modelsKP Z) (ident.mono_target_l (ov.transitive κ kv)),
        fun x y z xz yz => ((diag x z).mp xz).2.trans ((diag y z).mp yz).2.symm⟩
    obtain_dep ⟨f, fY, bij⟩ := sc_cantor_bernstein_l Z source.omega source.transitive model source.theory
      source.cardinal_mem v.property eY gY incl inj
    let f₀ : N.Domain := ⟨f, fY⟩
    exact (cv.2 a kv ⟨f₀, (readBijection f₀ a v).mpr bij⟩).elim

/-- 共同层以下的同一 `κ⁺`、有限 `κ` 幂和原正规测度。 -/
theoremₛ js_phalanx_shared_layer_successor_agreement_l
    {ω κ δ ρ τ C A α K X R P μ J Y S U : M.Domain}
    (earlySource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (lateSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J Y S)
    (oα : M.IsOrdinal α) (early : Ja_value_d A α X) (earlyAcc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (oμ : M.IsOrdinal μ) (late : Ja_value_d P μ Y) (lateAcc : Ra_acceptable_d (ZF.modelsKP Z) P μ)
    (τα : M.MemberSubset τ α) (τμ : M.mem τ μ)
    (earlyShared : Ja_value_d A τ C) (lateShared : Ja_value_d P τ C)
    (trace : ∀ x, M.mem x C → (M.mem x P ↔ M.mem x A))
    (oρ : M.IsOrdinal ρ) (height : Ra_height_d ρ C) (ρY : M.mem ρ Y)
    (ρCard : ∀ ζ f, M.mem ζ ρ → M.mem f Y → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ ρ)
    (lim : M.IsLimitOrdinal δ) (δρ : M.mem δ ρ)
    (next : Js_internal_cardinal_successor_d Z X κ δ)
    (measure : Js_phalanx_normal_measure_d Y κ U) :
    Js_internal_cardinal_successor_d Z Y κ δ ∧ Ea_agree_d ω κ X Y ∧
      Js_phalanx_normal_measure_d X κ U := by
  let Kpi := ZF.models_kpi_l Z
  obtain_dep ⟨oδ, κδ, δX, earlyCard, ordinalIndex⟩ :=
    js_phalanx_internal_successor_numbering_l Z earlySource next
  have oκ := oδ.mem κδ
  have δY := lateSource.transitive ρ ρY δ δρ
  have large := js_phalanx_no_small_injection_l Z lateSource oρ ρY ρCard δ δρ
  obtain_dep ⟨b, B, bτ, _, low, lowHeight, descend⟩ :=
    js_phalanx_shared_layer_subsets_l Z lateSource.omega oμ late lateAcc τμ lateShared height ρY lim δρ large
  have ob := (oμ.mem τμ).mem bτ
  have Csub := ja_value_mono_l Kpi τα earlyShared early
  have lowClosed := (ja_value_closed_l Kpi ob low).1
  have lateCard ζ f (ζδ : M.mem ζ δ) (fY : M.mem f Y)
      (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ δ) : False := by
    have fn := bij.1.1
    have sub : M.MemberSubset f B := by
      intro p hp
      obtain_dep ⟨x, y, tag⟩ := fn.1.1 p hp
      have edge : Rd_entry_d x y f := ⟨p, tag, hp⟩
      have xB := ((lowHeight x).mp (oδ.transitive ζ ζδ x (fn.input_mem_of_pairMember edge))).1
      have yB := ((lowHeight y).mp (fn.output_mem_of_pairMember edge)).1
      exact lowClosed .opair x y x xB yB xB p (rd_opair_value_l Z.1 tag)
    exact earlyCard ζ f ζδ (Csub f (descend f fY sub)) bij
  obtain ⟨forward, returned⟩ := js_phalanx_shared_layer_measure_return_l Z earlySource lateSource oα early
    earlyAcc oμ late lateAcc τα τμ earlyShared lateShared trace height ρY lim κδ δρ earlyCard large measure
  have agree : Ea_agree_d ω κ X Y := by
    intro n D V hn space sub
    refine ⟨forward n D V hn space sub, ?_⟩
    intro vY
    obtain_dep ⟨W, wB, fn⟩ := ja_finite_space_l Z lateSource.omega ob low ((lowHeight κ).mp κδ).1 hn
    have wSpace : Ep_space_d κ n W := fun f =>
      (fn f).trans ⟨fn0_of_function_l (ZF.modelsKP Z), fn0_function_l (ZF.modelsKP Z)⟩
    have eq := Z.1.eq_of_same_members W D (fun f => (wSpace f).trans (space f).symm)
    subst W
    exact Csub V (descend V vY (fun f hf => (ja_value_trans_l Kpi low) D wB f (sub f hf)))
  have small ζ (ζδ : M.mem ζ δ) : ∃ q, M.mem q Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q ζ κ := by
    obtain_dep ⟨q, qX, index⟩ := ordinalIndex ζ ζδ
    have qY := (js_phalanx_small_transitive_cover_l Z earlySource lateSource agree.subset_l oκ
      (oδ.mem ζδ).transitive (earlySource.transitive δ δX ζ ζδ) qX index).2
    exact ⟨q, qY, index⟩
  exact ⟨js_phalanx_late_successor_from_numbering_l Z lateSource oδ κδ δY lateCard small, agree, returned⟩

/-- 原比较的等号分支被早节点的实际内部后继基数排除。严格界之下获得
    晚节点的同一后继基数证书、双向的有限幂一致性和回返的同一个 `U`。 -/
theoremₛ js_phalanx_measure_comparison_cardinal_l
    {ω κ δ ρ X R Y S U : M.Domain}
    (comp : Js_phalanx_measure_comparison_d Z ω κ δ ρ X R Y S)
    (next : Js_internal_cardinal_successor_d Z X κ δ) (measure : Js_phalanx_normal_measure_d Y κ U) :
    M.mem δ ρ ∧ Js_internal_cardinal_successor_d Z Y κ δ ∧ Ea_agree_d ω κ X Y ∧
      Js_phalanx_normal_measure_d X κ U := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, earlySource, lateSource, oα, early, earlyAcc,
    oμ, late, lateAcc, τα, τμ, earlyShared, lateShared, trace, oρ, height, ρY, lim, bound, equalCase, ρCard⟩ := comp
  obtain_dep ⟨_, _, δX, earlyCard, _⟩ := js_phalanx_internal_successor_numbering_l Z earlySource next
  have δρ : M.mem δ ρ := by
    rcases bound with same | lt
    · rcases equalCase same with high | ⟨ζ, f, ζρ, fX, bij⟩
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (same.symm ▸ ((high δ).mpr ⟨δX, lim.1⟩))).elim
      · exact (earlyCard ζ f (same.symm ▸ ζρ) fX (same.symm ▸ bij)).elim
    · exact lt
  exact ⟨δρ, js_phalanx_shared_layer_successor_agreement_l Z earlySource lateSource oα early earlyAcc
    oμ late lateAcc τα τμ earlyShared lateShared trace oρ height ρY ρCard lim δρ next measure⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
