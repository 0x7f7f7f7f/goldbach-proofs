import Conjectures.YesMetaSetTheory.JensenSteelComparisonMeasureReadback.CoverComparisonComponent
import Conjectures.YesMetaSetTheory.JensenSteelComparisonExtenderOverlap.CoverComparisonHull
import YesMetaZFC.SetTheory.Collapse.Uniqueness

/-! # 共同司寇伦壳上的扩张子分量一致性

Jensen–Steel 5.6 的同临界点步骤。原壳的坍塌给出测试集的一个低迹表示。
把该表示沿两条实际比较腿送到共同目标，同一个目标对象同时读出两个分量。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private theoremₛ js_cover_collapse_test_trace_l
    (hZF : M.Models ZF) {H N f C D A B : M.Domain} (trans : M.TransitiveSet N) (collapse : Mc_iso_d H N f)
    (lowTrans : M.TransitiveSet C) (low : M.MemberSubset C H) (domain : M.MemberSubset D C)
    (image : Rd_entry_d A B f) : ∀ x, M.mem x D → (M.mem x B ↔ M.mem x A) := by
  let hKPi := ZF.models_kpi_l hZF
  intro x hx
  have xC := domain x hx
  obtain_dep ⟨y, _, xy⟩ := collapse.function.2.1 x (low x xC)
  have fixed := mc_fixed_transitive_l hKPi lowTrans low xC
    (collapse.toMc_map_d.canonical_l hKPi trans xy)
  subst y
  exact (collapse.member x A x B xy image).symm

private theoremₛ js_cover_transport_test_trace_l
    {ω X R c Y S d j D D' B B' A A' : M.Domain}
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d X Y j)
    (DD' : Rd_entry_d D D' j) (BB' : Rd_entry_d B B' j) (AA' : Rd_entry_d A A' j)
    (trace : ∀ x, M.mem x D → (M.mem x B ↔ M.mem x A)) :
    ∀ x, M.mem x D' → (M.mem x B' ↔ M.mem x A') := by
  let φ : Formula 1 3 := Formula.forallMem (.bound 2)
    (.iff (.mem .newest (.bound 1)) (.mem .newest (.bound 2)))
  let env (D B A : M.Domain) : Env M 3 := ⟨Fin.cases B (Fin.cases A (fun _ => D)), fun _ => D⟩
  have read D B A : Formula.satisfies (env D B A) φ ↔
      ∀ x, M.mem x D → (M.mem x B ↔ M.mem x A) := by
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff] <;> rfl
  have transport := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω tx ty mx my map φ
    (by exact ⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩)
    (.forallMem _ (.iff (.mem ..) (.mem ..))) (env D B A) (env D' B' A')
    (Fin.cases BB' (Fin.cases AA' (fun _ => DD')))
  exact (read D' B' A').mp (transport.mp ((read D B A).mpr trace))

/-- 对两条原尾图共同固定的全部指定元数的支撑，首用扩张子的分量一致。
    `cover` 是原壳坍塌对该有限幂的覆盖。两腿使用同一原源模型及同一终点模型。 -/
theoremₛ js_cover_comparison_component_agree_l
    {ω κ K X R c Y S d f g L L' E E' t t' n D Γ C labels keys eval tuples targetKeys targetEval : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ K X R) (oκ : M.IsOrdinal κ)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (leftLeg : Js_cover_measure_leg_d V ω κ X c Y d f L E t)
    (rightLeg : Js_cover_measure_leg_d V ω κ X c Y d g L' E' t')
    (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) eval keys X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetEval targetKeys Y)
    (tupleSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X tuples) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) keys labels tuples)
    (leftRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval f)
    (rightRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval g)
    (common : ∀ y, M.mem y Γ → (∃ x, Rd_entry_d x y f) ∧ (∃ x, Rd_entry_d x y g))
    (lowerTrans : M.TransitiveSet C) (domainLower : M.MemberSubset D C)
    (leftFixed : ∀ x, M.mem x C → Rd_entry_d x x f)
    (rightFixed : ∀ x, M.mem x C → Rd_entry_d x x g)
    (cover : ∀ A H, (∀ x, M.mem x A ↔ ∃ y, (M.mem y Γ ∨ M.mem y C) ∧ Rd_entry_d x y f) →
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X labels eval A H → ∃ N F, M.TransitiveSet N ∧ Mc_iso_d H N F ∧
        ∀ B, M.mem B X → M.MemberSubset B D → M.mem B N) :
    ∀ a U U', Fn0_d n L a → Fn0_d n L' a →
      (∀ i k x, Rd_entry_d i x a → Rd_entry_d k x a → i = k) →
      Rd_entry_d a U E → Rd_entry_d a U' E' → Rd_entry_d a a t → Rd_entry_d a a t' →
      ∀ B, M.mem B X → M.MemberSubset B D → (M.mem B U ↔ M.mem B U') := by
  have left := leftLeg.elementary_l V mx
  have right := rightLeg.elementary_l V mx
  obtain_dep ⟨A, H, read, hull, low, commonImage⟩ := js_cover_common_hull_l (ZFC.models_zf_l V) source.omega left.1 right.1
    sourceGraph targetGraph tupleSpace tableDomain leftRows rightRows common leftFixed rightFixed
  obtain_dep ⟨N, F, trans, collapse, coverage⟩ := cover A H read hull
  have DX := source.space_mem_l (ZFC.models_zf_l V) hn space
  obtain_dep ⟨Dl, _, hlD⟩ := left.1.1.2.2 D DX
  obtain_dep ⟨Dr, _, hrD⟩ := right.1.1.2.2 D DX
  intro a U U' aL aL' injective row row' tailFixed tailFixed' B BX sub
  obtain_dep ⟨A₀, A₀B⟩ := collapse.onto B (coverage B BX sub)
  obtain_dep ⟨A₁, Q, aq, bq⟩ := commonImage A₀ (collapse.function.bound_l A₀B).1
  obtain_dep ⟨Bl, _, hlB⟩ := left.1.1.2.2 B BX
  obtain_dep ⟨Br, _, hrB⟩ := right.1.1.2.2 B BX
  have leftTrace := js_cover_collapse_test_trace_l (ZFC.models_zf_l V) trans collapse lowerTrans low domainLower A₀B
  have rightTrace x (hx : M.mem x D) : M.mem x B ↔ M.mem x A₁ := by
    have l := Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) source.omega mx my left (leftFixed x (domainLower x hx)) aq
    have r := Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) source.omega mx my right (rightFixed x (domainLower x hx)) bq
    exact (leftTrace x hx).trans (l.trans r.symm)
  obtain_dep ⟨aDl, leftRead⟩ := leftLeg.read_l V source oκ mx my hn space aL injective row tailFixed sub hlB hlD
  obtain_dep ⟨aDr, rightRead⟩ := rightLeg.read_l V source oκ mx my hn space aL' injective row' tailFixed' sub hrB hrD
  have l := js_cover_transport_test_trace_l V source.omega source.transitive ty mx my left hlD hlB aq leftTrace a aDl
  have r := js_cover_transport_test_trace_l V source.omega source.transitive ty mx my right hrD hrB bq rightTrace a aDr
  exact leftRead.trans (l.trans (r.symm.trans rightRead.symm))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
