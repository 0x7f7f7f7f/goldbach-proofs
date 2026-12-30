import Conjectures.YesMetaSetTheory.JensenSteelPhalanxReturnOriginalMeasureFragment.PhalanxMeasureComparisonCardinal

/-! # 同一序列条目沿共同层回返

使用晚节点中的实际编号和满射，为原 Jensen 索引选取最小原像编号。
共同索引高度的内部基数性迫使条目索引严格较低。若原扩张子也属于共同层，
该层的配对闭包与序列迹回收同一个三元组，有限幂一致性转移其总性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_phalanx_surjection_index_l
    {ω κ J Y S D δ ν g e : M.Domain} (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J Y S)
    (oδ : M.IsOrdinal δ) (dY : M.mem D Y) (δY : M.mem δ Y) (νY : M.mem ν Y)
    (gY : M.mem g Y) (eY : M.mem e Y)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g D ν)
    (onto : ∀ v, M.mem v ν → ∃ x, M.mem x D ∧ Rd_entry_d x v g)
    (number : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D δ) :
    ∃ q, M.mem q Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q ν δ := by
  obtain_dep ⟨_, model⟩ := source.code
  let hit v i := ∃ x, M.mem x D ∧ Rd_entry_d x v g ∧ Rd_entry_d x i e
  let φ : BinarySchema 3 := {
    code := closedₛ .conj (Formula.existsMem (.bound 2)
      (.conj (rd_entry0_m .newest (.bound 2) (.bound 4)) (rd_entry0_m .newest (.bound 1) (.bound 5))))
      (Formula.forallMem .newest (Formula.forallMem (.bound 3)
        (.imp (rd_entry0_m .newest (.bound 3) (.bound 5)) (.neg (rd_entry0_m .newest (.bound 1) (.bound 6)))))) }
  let ρ : Env M 3 := ⟨Fin.cases D (Fin.cases g (fun _ => e)), fun _ => D⟩
  have sat v i : φ.denote ρ v i ↔
      hit v i ∧ ∀ j, M.mem j i → ∀ x, M.mem x D → Rd_entry_d x v g → ¬ Rd_entry_d x j e := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_existsMem_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, Formula.satisfies_neg_iff, rd_entry0_sat_l Z.1]
    rfl
  have total v (vν : M.mem v ν) : ∃ i, M.mem i δ ∧ φ.denote ρ v i := by
    obtain_dep ⟨x, xD, xv⟩ := onto v vν
    obtain_dep ⟨j, jδ, xj⟩ := number.1.2.2 x xD
    obtainₛ B, spec := ⟪i ∈ δ | ∃ t ∈ D, rd_entry0_sat_l(t, v, g) ∧ rd_entry0_sat_l(t, i, e)⟫
    have read i : M.mem i B ↔ M.mem i δ ∧ hit v i := spec i
    obtain_dep ⟨i, iB, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨j, (read j).mpr ⟨jδ, x, xD, xv, xj⟩⟩
    obtain ⟨iδ, occurs⟩ := (read i).mp iB
    refine ⟨i, iδ, (sat v i).mpr ⟨occurs, ?_⟩⟩
    intro a ai t tD tv ta
    exact least a ((read a).mpr ⟨oδ.transitive i iδ a ai, t, tD, tv, ta⟩) ai
  obtain_dep ⟨q, qY, fq, choice⟩ := sc_uniform_source_l Z source.omega source.transitive model source.theory
    φ (by
      simp only [schema_read, φ]
      exact .conj (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
        (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (rd_entry0_delta_l ..))))))
    ρ (Fin.cases dY (Fin.cases gY (fun _ => eY))) νY δY total
  refine ⟨q, qY, ⟨fn0_function_l (ZF.modelsKP Z) fq, ?_⟩⟩
  intro v w i vi wi
  obtain_dep ⟨x, _, xv, xi⟩ := ((sat v i).mp (choice v i vi)).1
  obtain_dep ⟨y, _, yw, yi⟩ := ((sat w i).mp (choice w i wi)).1
  exact fn.1.2 x v w xv ((number.2 x y i xi yi).symm ▸ yw)

/-- 把给定满射的目标认作实际序列索引。若其编号域在晚节点中可注入
    `κ⁺`，则索引低于原共同层。原扩张子属于该层时，带同一个行码回到
    早节点的谓词，并在那里继续决定同一批有限幂子集。 -/
theoremₛ js_phalanx_measure_sequence_return_l
    {ω κ δ ρ τ C A α K X R P μ J Y S U ν row ℓ F D g e : M.Domain}
    (earlySource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (lateSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J Y S)
    (oα : M.IsOrdinal α) (early : Ja_value_d A α X) (earlyAcc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (oμ : M.IsOrdinal μ) (late : Ja_value_d P μ Y) (lateAcc : Ra_acceptable_d (ZF.modelsKP Z) P μ)
    (τα : M.MemberSubset τ α) (τμ : M.mem τ μ)
    (earlyShared : Ja_value_d A τ C) (lateShared : Ja_value_d P τ C)
    (trace : ∀ x, M.mem x C → (M.mem x P ↔ M.mem x A))
    (oρ : M.IsOrdinal ρ) (height : Ra_height_d ρ C) (ρY : M.mem ρ Y)
    (lim : M.IsLimitOrdinal δ) (bound : δ = ρ ∨ M.mem δ ρ)
    (equalCase : δ = ρ → Ra_height_d ρ X ∨
      ∃ ζ f, M.mem ζ ρ ∧ M.mem f X ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ ρ)
    (ρCard : ∀ ζ f, M.mem ζ ρ → M.mem f Y → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ ρ)
    (next : Js_internal_cardinal_successor_d Z X κ δ)
    (measure : Js_phalanx_normal_measure_d Y κ U)
    (oν : M.IsOrdinal ν) (νY : M.mem ν Y) (dY : M.mem D Y) (gY : M.mem g Y) (eY : M.mem e Y)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g D ν)
    (onto : ∀ v, M.mem v ν → ∃ x, M.mem x D ∧ Rd_entry_d x v g)
    (number : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D δ)
    (rowP : M.mem row P) (tag : Rd_triple_d row ν κ F) (fC : M.mem F C)
    (family : Em_source_d ω κ ℓ Y F) :
    M.mem ν ρ ∧ M.mem row C ∧ M.mem row A ∧ Em_source_d ω κ ℓ X F ∧
      Js_internal_cardinal_successor_d Z Y κ δ ∧ Js_phalanx_normal_measure_d X κ U := by
  have comp : Js_phalanx_measure_comparison_d Z ω κ δ ρ X R Y S :=
    ⟨K, J, A, α, P, μ, τ, C, earlySource, lateSource, oα, early, earlyAcc, oμ, late, lateAcc,
      τα, τμ, earlyShared, lateShared, trace, oρ, height, ρY, lim, bound, equalCase, ρCard⟩
  obtain ⟨δρ, lateNext, agree, returned⟩ := js_phalanx_measure_comparison_cardinal_l Z comp next measure
  have δY := lateSource.transitive ρ ρY δ δρ
  have forbidLarge := js_phalanx_no_small_injection_l Z lateSource oρ ρY ρCard δ δρ
  obtain_dep ⟨q, qY, inject⟩ := js_phalanx_surjection_index_l Z lateSource lim.1 dY δY νY gY eY fn onto number
  have νρ : M.mem ν ρ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oν oρ with eq | lt | gt
    · exact (forbidLarge q qY (eq ▸ inject)).elim
    · exact lt
    · obtain_dep ⟨f, fY, restricted⟩ := ja_restrict_injection_l Z oμ late qY ρY δY inject (oν.transitive ρ gt)
      exact (forbidLarge f fY restricted).elim
  obtain_dep ⟨_, κδ, _, _, _⟩ := js_phalanx_internal_successor_numbering_l Z earlySource next
  have νC := ((height ν).mp νρ).1
  have κC := ((height κ).mp (oρ.transitive δ δρ κ κδ)).1
  have closed := (ja_value_closed_l (ZF.models_kpi_l Z) (oμ.mem τμ) lateShared).1
  have rowC := closed .triple ν κ F νC κC fC row (rd_triple_value_l Z.1 tag)
  have reverse : Ea_agree_d ω κ Y X := fun n W B hn space sub => (agree n W B hn space sub).symm
  exact ⟨νρ, rowC, (trace row rowC).mp rowP, family.transfer_l reverse, lateNext, returned⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
