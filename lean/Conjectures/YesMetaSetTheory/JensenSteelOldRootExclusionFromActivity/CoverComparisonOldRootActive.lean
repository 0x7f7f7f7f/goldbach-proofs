import Conjectures.YesMetaSetTheory.JensenSteelComparisonExcludesOldRoot.CoverComparisonFirstArrow
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeBound
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax

/-! # 旧根比较枝的首个活动后继

Jensen–Steel 5.6。首个非根后继的实际施加前驱是旧根，因而该后继
不能由恒等填充给出。从同一原活动行读出载荷，再用原 ν 表约束其临界点。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原后继的载荷无需假设。最早前驱规则将其临界点放在旧根的实际
    交换点以下，原交换点的界再给出临界点的界。 -/
theoremₛ Js_cover_branch_start_d.old_root_payload_below_l
    {ω a β T Q G E A Degrees N L D r t s i p e h cut : M.Domain}
    (start : Js_cover_branch_start_d a β T G E r t s i p e h)
    (tree : Js_phalanx_tables_d Z a β T Q G E A Degrees N L D)
    (step : It_step_d Z ω T Q G E i s) (oldRoot : M.mem r a)
    (first : Js_first_exchange_d T E N)
    (exchangeBound : ∀ ν, Rd_entry_d r ν N → M.MemberSubset ν cut) :
    ∃ κ ℓ F ν, It_payload_d p κ ℓ F ∧ Rd_entry_d r ν N ∧ M.mem κ ν ∧ M.mem κ cut := by
  obtain_dep ⟨k, _, _, _, _, p₀, pred, _, _, _, _, operation, kind⟩ := step
  have samePred := pred.unique_l Z tree.order start.predecessor start.node
  have sameOperation := tree.moves.2 i p₀ p operation start.operation
  subst k p₀
  rcases kind with ⟨_, padding, _, _⟩ | active
  · have earlier : M.mem r i := by
      rcases (start.successor a).mp start.after_roots with ai | same
      · have oi := (tree.order.ordinal.mem start.node).mem start.successor.predecessor_mem
        exact oi.transitive a ai r oldRoot
      · exact (Z.1.eq_of_same_members a i same) ▸ oldRoot
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (padding ▸ earlier)).elim
  · obtain_dep ⟨κ, ℓ, F, _, _, _, _, payload, _⟩ := active
    obtain_dep ⟨⟨ν, row, below⟩, _⟩ :=
      (first i s p κ ℓ F start.successor start.operation payload r start.predecessor.1).mp
        start.predecessor
    exact ⟨κ, ℓ, F, ν, payload, row, below, exchangeBound ν row κ below⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
