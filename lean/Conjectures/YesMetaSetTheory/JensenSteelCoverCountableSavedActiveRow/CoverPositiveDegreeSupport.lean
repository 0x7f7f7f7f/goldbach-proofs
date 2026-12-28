import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteFold
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalCompression
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace

/-! # 有限支撑的施加层内编号

Jensen–Steel 5.16，MSS 3.17。临界点属于实际约化层时，该层包含每个固定
有限 κ 幂。用同一层中的序数方块单射折叠坐标，取得层内的 κ 编号。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 有限 κ 幂和把它注入 κ 的实际函数都属于给定 Jensen 层。 -/
theoremₛ js_cover_positive_support_index_l
    {ω A α Y κ n D : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (level : Ja_value_d A α Y)
    (κY : M.mem κ Y) (lim : M.IsLimitOrdinal κ)
    (nw : M.mem n ω) (space : Ep_space_d κ n D) :
    M.mem D Y ∧ ∃ e, M.mem e Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D κ := by
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) level
  obtain_dep ⟨D₀, d₀Y, full⟩ := ja_finite_space_l Z hw oa level κY nw
  have dY : M.mem D Y := (Z.1.eq_of_same_members D₀ D fun s =>
    (full s).trans ⟨fun h => (space s).mpr (fn0_of_function_l (ZF.modelsKP Z) h),
      fun h => fn0_function_l (ZF.modelsKP Z) ((space s).mp h)⟩) ▸ d₀Y
  obtain_dep ⟨B, J, bY, jY, product, injective⟩ := ja_square_into_l Z hw oa level lim κY
  obtain_dep ⟨z, zero, zw⟩ := hw.1.1
  have natural := ra_limit_omega_l Z hw lim
  obtain_dep ⟨l, successor, lw⟩ := hw.1.2 n nw
  obtain_dep ⟨G, gY, pool⟩ := ja_finite_space_l Z hw oa level κY lw
  let ρ : Env M 7 := ⟨fun j => [κ, B, J, z, n, l, G].get j, fun _ => z⟩
  let φ : Delta0BinarySchema 7 := {
    code := closedₛ Formula.existsMem (.bound 8)
      (ra_ff_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
        (.bound 1) .newest (.bound 2))
    delta0 := deltaₛ .existsMem _ (ra_ff_delta_l ..) }
  have read v s : φ.toBinarySchema.denote ρ v s ↔
      ∃ H, M.mem H G ∧ Ra_ff_d κ B J z n l s H v := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, ra_ff_sat_l (ZF.modelsKP Z)] <;> rfl
  have total s (hs : M.mem s D) : ∃ v, M.mem v κ ∧ φ.toBinarySchema.denote ρ v s := by
    obtain_dep ⟨l', H, v, fold⟩ := ra_ff_exists_l Z hw zero (natural z zw) product injective.1 nw
      ((space s).mp hs)
    have eq := Structure.SuccessorOf.eq Z.1 successor fold.1
    subst l'
    exact ⟨v, (fold.2.2.1.bound_l fold.2.2.2.2.1).2,
      (read v s).mpr ⟨H, (pool H).mpr (fn0_function_l (ZF.modelsKP Z) fold.2.2.1), fold⟩⟩
  have inside : ∀ j, M.mem (ρ.bound j) Y :=
    Fin.cases κY (Fin.cases bY (Fin.cases jY (Fin.cases (tr κ κY z (natural z zw))
      (Fin.cases (tr κ κY n (natural n nw)) (Fin.cases (tr κ κY l (natural l lw))
        (Fin.cases gY (fun j => j.elim0)))))))
  obtain_dep ⟨e, eY, fn, rows⟩ := ja_uniform_l Z oa level dY κY φ ρ inside total
  refine ⟨dY, e, eY, ⟨fn0_function_l (ZF.modelsKP Z) fn, ?_⟩⟩
  intro s t v sv tv
  obtain_dep ⟨_, _, left⟩ := (read v s).mp (rows s v sv)
  obtain_dep ⟨_, _, right⟩ := (read v t).mp (rows t v tv)
  exact left.injective_l Z hw nw injective right

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
