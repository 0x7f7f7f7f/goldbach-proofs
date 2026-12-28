import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableSavedActiveRow.CoverPositiveDegreeFormula
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootShift.CoverEarlyRootAtoms

/-! # 施加腿的 κ ↦ κ' 固定点接口

Jensen–Steel 5.16，MSS 3.17。施加腿的根映射把临界点 κ 送到像点 κ'，同时固定 κ 以下的
每个序数。原有限 κ 幂的每个点都是固定点坐标的有限元组，因此整张幂的点在施加腿下逐点固定。
所属腿的对应事实是 `js_cover_early_root_measure_l` 中的 `Rd_entry_d A A σ`，那里 κ 本身是固定点。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 施加腿的固定点/像点接口：根映射把 κ 送到像点 κ' 并固定 κ 以下各点时，
    原有限 κ 幂的每个点仍被逐点固定。 -/
theoremₛ js_cover_positive_degree_space_fixed_l
    {ω κ κ' K₀ K₁ C C' R R' c c' π n D : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ C R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ C' R')
    (mc : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R) (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c' C C' π) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) C π κ κ')
    (nw : M.mem n ω) (space : Ep_space_d κ n D) :
    ∀ x, M.mem x D → Rd_entry_d x x π := by
  intro x hx
  exact js_cover_fixed_critical_tuple_l Z source target mc mc' root critical.image
    critical.fixed nw space (s := x) hx

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
