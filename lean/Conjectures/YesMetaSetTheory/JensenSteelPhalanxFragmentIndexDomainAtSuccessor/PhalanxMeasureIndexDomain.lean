import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFragmentIndexDomainAtSuccessor.PhalanxInternalSuccessorNumbering
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint

/-! # 原扩张子索引满射的定义域

Steel《An Outline of Inner Model Theory》2.5(3) 的定义域是原低层的
相对幂集与原自然长度的有限子集的积。对同一 `δ = κ⁺`，先从共同层读出
高度为 `δ` 的低层及其原编号。晚节点中的相对幂集和有限子集集都从这层分离，
随后在晚节点中把积单射到同一个 `δ`。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_phalanx_fragment_finite_domain_l
    {ω κ K P μ Y S b B δ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K Y S)
    (oμ : M.IsOrdinal μ) (late : Ja_value_d P μ Y) (ob : M.IsOrdinal b) (low : Ja_value_d P b B)
    (height : Ra_height_d δ B) (κB : M.mem κ B) (bY : M.mem B Y) (δY : M.mem δ Y) :
    ∃ T, M.mem T Y ∧ M.MemberSubset T B ∧
      ∀ a, M.mem a T ↔ M.MemberSubset a δ ∧ Finite_d (kp_pair_l (ZF.modelsKP Z)) ω a := by
  obtain_dep ⟨E, eY, space⟩ := (source.sequences_l (ZF.modelsKP Z)).1 δ δY
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (fn0_m (.bound 1) (.bound 2) .newest)
        (Formula.forallMem (.bound 2) (Formula.existsMem (.bound 2)
          (rd_entry0_m .newest (.bound 1) (.bound 2))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _
      (.conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))))) }
  let env : Env M 2 := ⟨Fin.cases ω (fun _ => E), fun _ => ω⟩
  have sat a : φ.toUnarySchema.denote env a ↔
      ∃ n, M.mem n ω ∧ ∃ f, M.mem f E ∧ Fn0_d n a f ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) f n a := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_forallMem_iff, fn0_sat_l Z.1, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨T, tY, separated⟩ := ja_separation_l Z oμ late bY φ env
    (Fin.cases source.omega_mem (fun _ => eY))
  refine ⟨T, tY, fun a ha => ((separated a).mp ha).1, fun a => ?_⟩
  constructor
  · intro ha
    obtain_dep ⟨n, nw, f, fE, fn, onto⟩ := (sat a).mp ((separated a).mp ha).2
    obtain_dep ⟨_, _, toδ⟩ := (space f).mp fE
    have aδ : M.MemberSubset a δ := by
      intro x xa
      obtain_dep ⟨i, _, ix⟩ := onto x xa
      exact toδ.output_mem_of_pairMember ix
    exact ⟨aδ, ZF.finite_image_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega
      ⟨n, nw, ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun _ hi => hi)⟩ (fn0_function_l (ZF.modelsKP Z) fn) onto⟩
  · rintro ⟨sub, finite⟩
    have aB := rd_finite_mem_l Z source.omega (ja_value_closed_l (ZF.models_kpi_l Z) ob low).1
      κB finite (fun x xa => ((height x).mp (sub x xa)).1)
    obtain_dep ⟨l, lw, small⟩ := finite
    obtain_dep ⟨n, f, nw, _, bij⟩ := ZF.small_enumeration_l (kp_pair_l (ZF.modelsKP Z)) Z
      (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega) lw small
    have fE := (space f).mpr ⟨n, nw, bij.1.1.mono_target_l (kp_pair_l (ZF.modelsKP Z)) sub⟩
    exact (separated a).mpr ⟨aB, (sat a).mpr ⟨n, nw, f, fE, fn0_of_function_l (ZF.modelsKP Z) bij.1.1, bij.2⟩⟩

/-- 为自然长度为 `δ` 的原测度片段构造 2.5(3) 的实际满射定义域及编号。
    这里有限支撑用原有限集合表示，定义域本身属于晚节点。 -/
theoremₛ js_phalanx_fragment_index_domain_l
    {ω κ K P μ Y S τ C δ ρ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K Y S)
    (oμ : M.IsOrdinal μ) (late : Ja_value_d P μ Y) (acc : Ra_acceptable_d (ZF.modelsKP Z) P μ)
    (τμ : M.mem τ μ) (shared : Ja_value_d P τ C) (height : Ra_height_d ρ C)
    (ρY : M.mem ρ Y) (lim : M.IsLimitOrdinal δ) (δρ : M.mem δ ρ)
    (next : Js_internal_cardinal_successor_d Z Y κ δ) :
    ∃ b B A T D e, Ja_value_d P b B ∧ Ra_height_d δ B ∧
      (∀ V, M.mem V A ↔ M.mem V B ∧ M.MemberSubset V κ) ∧ Source_d Y κ A ∧
      (∀ a, M.mem a T ↔ M.MemberSubset a δ ∧ Finite_d (kp_pair_l (ZF.modelsKP Z)) ω a) ∧
      M.mem A Y ∧ M.mem T Y ∧ M.mem D Y ∧ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D A T ∧
      M.mem e Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D δ := by
  let Kpi := ZF.models_kpi_l Z
  obtain_dep ⟨oδ, κδ, δY, cardδ, _⟩ := js_phalanx_internal_successor_numbering_l Z source next
  have oκ := oδ.mem κδ
  have oτ := oμ.mem τμ
  have δC := ((height δ).mp δρ).1
  have κC := (ja_value_trans_l Kpi shared) δ δC κ κδ
  have cSub := ja_value_mono_l Kpi (oμ.transitive τ τμ) shared late
  obtain_dep ⟨b, B, bτ, bC, low, hB⟩ :=
    ja_en_prefix_layer_l Z source.omega oτ shared lim δC
  have ob := oτ.mem bτ
  have bμ := oμ.transitive τ τμ b bτ
  have κB := ((hB κ).mp κδ).1
  obtain_dep ⟨f, fC, index⟩ := ja_prefix_ordinal_injection_l Z source.omega oτ shared ob low bC δC lim hB
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ Formula.subset .newest (.bound 1)
    delta0 := by rw [Definitional.ClosedFormula.erase_of_open]; exact .atom .. }
  let env : Env M 1 := ⟨fun _ => κ, fun _ => κ⟩
  have sat V : φ.toUnarySchema.denote env V ↔ M.MemberSubset V κ := by
    simp only [φ, schema_read, Formula.satisfies_subset_iff]
    rfl
  obtain_dep ⟨A, aC, spec⟩ := ja_separation_l Z oτ shared bC φ env (fun _ => κC)
  have powerB V : M.mem V A ↔ M.mem V B ∧ M.MemberSubset V κ :=
    (spec V).trans (and_congr_right fun _ => sat V)
  have bSub := ja_value_mono_l Kpi (oμ.transitive b bμ) low late
  have noSmall := js_phalanx_no_small_injection_l Z source oδ δY cardδ κ κδ
  have power : Source_d Y κ A := by
    intro V
    refine (powerB V).trans (and_congr_left fun sub => ?_)
    exact ⟨bSub V, fun vY => ra_acceptable_initial_subset_l Z oμ late acc bμ low oκ κB δY
      (fun x hx => ((hB x).mp hx).1) noSmall vY sub⟩
  obtain_dep ⟨T, tY, tSub, finite⟩ :=
    js_phalanx_fragment_finite_domain_l Z source oμ late ob low hB κB (cSub B bC) δY
  have aY := cSub A aC
  have fY := cSub f fC
  obtain_dep ⟨q, qY, qi⟩ := ja_restrict_injection_l Z oμ late fY aY δY index
    (fun V vA => ((powerB V).mp vA).1)
  obtain_dep ⟨s, sY, si⟩ := ja_restrict_injection_l Z oμ late fY tY δY index tSub
  obtain_dep ⟨_, model⟩ := source.code
  have ωδ : M.MemberSubset ω δ := fun n nw => oδ.transitive κ κδ n (source.below n nw)
  obtain_dep ⟨_, wide⟩ := source.rebase_l δY ωδ
    (sc_ordinal_small_l Z source.omega source.transitive model source.theory δY oδ)
  obtain_dep ⟨D, dY, product⟩ := (source.algebra_l (ZF.modelsKP Z)).product A T aY tY
  obtain_dep ⟨e, eY, inject⟩ := ep_product_index_l Z wide aY tY dY product qY sY
    (Sc_index_d.of_injection_l (ZF.modelsKP Z) oδ qi) (Sc_index_d.of_injection_l (ZF.modelsKP Z) oδ si)
  exact ⟨b, B, A, T, D, e, low, hB, powerB, power, finite, aY, tY, dY, product, eY, inject⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
