import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.CoverEarlyRootCanonicalCutCarrier
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import YesMetaZFC.Model.SetTheory.Relations.OmegaEvaluation

/-! # Claim 5.23 的统一 Jensen 截口

见证矩阵的五个坐标在传递源内部量化。实际见证码属于源时，它的
所有坐标也属于源。有限支撑统一化给出源内行图，行图的精确值域
再进入一个实际 Jensen 微层。该层同时容纳每行候选的全部原序前驱。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private noncomputable def js_early_skolem_row_matrix_m : Formula 1 11 :=
  .conj (rt_tuple0_m (fun j : Fin 5 => .bound ⟨j.val, by omega⟩) (.bound 5))
    (.conj (ra_cut_m (.bound 7) (.bound 1) (.bound 2))
      (ra_swc_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
        (.bound 8) (.bound 9) (.bound 10) (.bound 6)))

private theoremₛ js_early_skolem_row_matrix_delta_l : js_early_skolem_row_matrix_m.IsDelta0 :=
  .conj (rt_tuple0_delta_l ..) (.conj (ra_cut_delta_l ..) (ra_swc_delta_l ..))

private theoremₛ js_early_skolem_row_matrix_closed_l : js_early_skolem_row_matrix_m.FreeClosed :=
  ⟨rt_tuple0_closed_l _ _ (fun _ => rfl) rfl,
    ra_cut_m_freeClosed _ _ _ rfl rfl rfl, by refine_balance [ra_swc_m_freeClosed, Eq.refl]⟩

private noncomputable def js_early_skolem_row_schema : BinarySchema 4 where
  code := closedₛ[by exact (rt_exists_closed_l _).mpr js_early_skolem_row_matrix_closed_l]
    rt_exists_m 5 js_early_skolem_row_matrix_m

private theoremₛ js_early_skolem_row_read_l
    {c X R : M.Domain} (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1) 4)
    (s w : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1).Domain) :
    js_early_skolem_row_schema.denote ρ s w ↔
      Js_early_skolem_witness_pack_d (ZF.modelsKP Z) (ρ.bound 0).val X (ρ.bound 1).val
        (ρ.bound 2).val (ρ.bound 3).val s.val w.val := by
  let η := (ρ.push s).push w
  have read v :
      Formula.satisfies (rt_push_d η 5 v) js_early_skolem_row_matrix_m ↔
        Rt_tuple_d (fun i => (v i).val) w.val ∧
        Ra_cut_d (ρ.bound 0).val (v 1).val (v 2).val ∧
        Ra_swc_d (ZF.modelsKP Z) (v 0).val (v 1).val (v 2).val (v 3).val (v 4).val
          (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val s.val := by
    rw [smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model tr js_early_skolem_row_matrix_delta_l]
    simp only [js_early_skolem_row_matrix_m, Formula.satisfies_conj_iff,
      rt_tuple0_sat_l Z.1, ra_cut_sat_l, ra_swc_sat_l (ZF.modelsKP Z)]
    rfl
  rw [BinarySchema.denote_iff]
  simp only [js_early_skolem_row_schema, schema_read, rt_exists_sat_l]
  change (∃ v, Formula.satisfies (rt_push_d η 5 v) js_early_skolem_row_matrix_m) ↔ _
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨fun i => (v i).val, fun i => (v i).property, (read v).mp hv⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨fun i => ⟨v i, hv i⟩, (read (fun i => ⟨v i, hv i⟩)).mpr h⟩

/-- 仅用逐点见证即可得到实际源内行图和它的共同值域。 -/
theoremₛ js_early_skolem_uniform_witness_carrier_l
    {ω κ K X R c A u a i n D : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hn : M.mem n ω) (space : Ep_space_d κ n D) (hD : M.mem D X)
    (hA : M.mem A X) (hu : M.mem u X) (ha : M.mem a X) (hi : M.mem i X)
    (rows : ∀ s, M.mem s D → ∃ r, M.mem r X ∧
      Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s r) :
    ∃ f E, M.mem f X ∧ M.mem E X ∧ Fn0_d D E f ∧
      ∀ s r, Rd_entry_d s r f → Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s r := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1
  let D₀ : N.Domain := ⟨D, hD⟩
  let ρ : Env N 4 :=
    ⟨Fin.cases ⟨A, hA⟩ (Fin.cases ⟨u, hu⟩ (Fin.cases ⟨a, ha⟩ (fun _ => ⟨i, hi⟩))),
      fun _ => D₀⟩
  have total (s : N.Domain) (hs : N.mem s D₀) : ∃ r, js_early_skolem_row_schema.denote ρ s r := by
    have hsD := (smem_member_l (kp_pair_l (ZF.modelsKP Z)) model.1 model.2 s D₀).mp hs
    obtain_dep ⟨r, hr, pack⟩ := rows s.val hsD
    exact ⟨⟨r, hr⟩, (js_early_skolem_row_read_l Z model source.transitive ρ s ⟨r, hr⟩).mpr pack⟩
  obtain_dep ⟨F, B, fn, valid⟩ := (source.uniform_l Z hn space).formula_l (kp_pair_l (ZF.modelsKP Z)) Z
    source.omega model.1.2.1 D₀ js_early_skolem_row_schema ρ total
  have ext := smem_ext_l (kp_pair_l (ZF.modelsKP Z)) model.1 model.2 source.transitive Z.1
  have fn0_read (l r f : N.Domain) : Fn0_d l r f ↔ Fn0_d l.val r.val f.val := by
    let ξ : Env N 3 := ⟨Fin.cases l (Fin.cases r (fun _ => f)), fun _ => l⟩
    let φ : Formula 1 3 := fn0_m (.bound 0) (.bound 1) (.bound 2)
    exact (fn0_sat_l ext ξ ..).symm.trans
      ((smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model source.transitive (φ := φ) (fn0_delta_l ..) ξ).trans (fn0_sat_l Z.1 _ ..))
  have entry_read (s r : N.Domain) : Rd_entry_d s r F ↔ Rd_entry_d s.val r.val F.val := by
    let ξ : Env N 3 := ⟨Fin.cases s (Fin.cases r (fun _ => F)), fun _ => s⟩
    let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
    exact (rd_entry0_sat_l ext ξ ..).symm.trans
      ((smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) model source.transitive (φ := φ) (rd_entry0_delta_l ..) ξ).trans (rd_entry0_sat_l Z.1 _ ..))
  have ff := (fn0_read D₀ B F).mp fn
  obtain_dep ⟨E, hE, range⟩ :=
    sc_range_source_l Z source.omega source.transitive model theory F.property
  refine ⟨F.val, E, F.property, hE, ff.retarget_l (fun s r sr => (range r).mpr ⟨s, sr⟩), ?_⟩
  intro s r edge
  have bounds := ff.bound_l edge
  let x : N.Domain := ⟨s, source.transitive D hD s bounds.1⟩
  let y : N.Domain := ⟨r, source.transitive B.val B.property r bounds.2⟩
  exact (js_early_skolem_row_read_l Z model source.transitive ρ x y).mp
    (valid x y ((entry_read x y).mpr edge))

/-- 统一见证行的值域给出一个真实 Jensen 截口。对每个有限支撑输入，
    该截口内的有界最小值式读出规范 Skolem 值。 -/
theoremₛ js_early_skolem_uniform_jensen_minimum_read_l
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
    ∃ Cw, M.mem Cw X ∧ M.TransitiveSet Cw ∧
      ∀ s, M.mem s D → ∀ x,
        (js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
          (js_early_skolem_bounded_minimum_env A Cw L u a i) s x ↔
          Ra_sw_val_d (ZF.modelsKP Z) A X L u a i s x) := by
  obtain_dep ⟨f, E, _, hE, ff, row⟩ :=
    js_early_skolem_uniform_witness_carrier_l Z source model theory hn space hD hA hu ha hi rows
  obtain_dep ⟨Cw, hCw, trCw, sub, image, inside⟩ :=
    js_early_skolem_jensen_cut_carrier_l Z oa level og order hE
  have wo := (ra_order_coherence_l (ZF.models_kpi_l Z) og order).2.1
  have prior t r (hrX : M.mem r X) (edge : Rd_entry_d t r L) : M.mem t X := by
    obtain_dep ⟨b, V, hVX, S, ob, localOrder, hrV⟩ := ja_order_cover_l Z oa level hrX
    have cut := ra_order_inside_l (ZF.models_kpi_l Z) ob og localOrder order hVX
    exact cut.1 t (((cut.2 t r hrV).mp edge).1)
  refine ⟨Cw, hCw, trCw, fun s hs x => ?_⟩
  obtain_dep ⟨r, hr, sr⟩ := ff.2.1 s hs
  have hrC := image r hr
  exact js_early_skolem_initial_order_bounded_minimum_read_l Z sub trCw wo prior hrC
    (Js_early_skolem_witness_pack_d.of_mem_l trCw hrC (row s r sr))
    (fun t _ edge => inside t r hr edge)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
