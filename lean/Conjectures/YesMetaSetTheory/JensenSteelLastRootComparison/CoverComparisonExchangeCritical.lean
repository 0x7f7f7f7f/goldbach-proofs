import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeBound
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxOwnerPowers
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement

/-! # 原交换点约束活动箭头的临界点

Jensen–Steel 5.6。末根之前的原交换行阻止其后活动前驱使用临界点
低于交换值的扩张子。实际固定性通过同一步的原良基超幂读取。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 如果原 `ν` 表的 `h` 行早于实际施加前驱，那么该活动箭头固定整条原交换序数以下。 -/
theoremₛ js_cover_comparison_exchange_step_fixed_l
    {ω T Q E N h cut i s k c d b f p : M.Domain}
    (sources : ∀ v e, Rd_entry_d v e Q → It_source_d Z ω e)
    (literal : ∀ v e, Rd_entry_d v e Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) e)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d h cut N)
    (oCut : M.IsOrdinal cut) (earlier : M.mem h k)
    (succ : M.SuccessorOf s i) (pred : It_pred_d T k s)
    (ownerRow : Rd_entry_d i c Q) (parentRow : Rd_entry_d k d Q) (targetRow : Rd_entry_d s b Q)
    (move : Rd_entry_d i p E) (active : It_active_d Z ω c d b f p) :
    ∀ x, M.mem x cut → Rd_entry_d x x f := by
  have operation := active
  obtain_dep ⟨κ, ℓ, F, _, _, _, _, payload, _⟩ := operation
  have cannot := ((first i s p κ ℓ F succ move payload k pred.1).mp pred).2 h cut earlier exchange
  obtain_dep ⟨P, A, _, ownerModel, owner⟩ := (sources i c ownerRow).mem_l Z (literal i c ownerRow)
  obtain_dep ⟨X, R, _, parentModel, parent⟩ := (sources k d parentRow).mem_l Z (literal k d parentRow)
  obtain_dep ⟨Y, S, target, targetTrans⟩ := literal s b targetRow
  obtain_dep ⟨loc, agree, ultra⟩ := active.read_l Z owner parent ownerModel parentModel target targetTrans payload
  have oκ := (loc.ordinals_l (ZF.modelsKP Z) owner.transitive owner.code).1
  have bound : M.MemberSubset cut κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oCut oκ with same | lt | gt
    · exact fun x hx => same ▸ hx
    · exact oκ.transitive cut lt
    · exact (cannot gt).elim
  obtain_dep ⟨_, κP, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  obtain_dep ⟨_, ownerκ⟩ := owner.rebase_l κP (oκ.transitive ω pre.1.2.2.1)
    (sc_ordinal_small_l Z owner.omega owner.transitive ownerModel owner.theory κP oκ)
  obtain_dep ⟨_, source⟩ := agree.subset_l.alphabet_l Z ownerκ parent oκ
  have powers := js_phalanx_owner_finite_powers_l Z owner loc
  have family := (loc.measures_l Z owner.omega (ownerκ.read_source_l Z) ownerκ.code ownerκ.theory powers).transfer_l agree
  have reverse : Ea_agree_d ω κ X P := fun n D B hn space sub => (agree n D B hn space sub).symm
  have emb := ultra.elementary_l Z parentModel.1 target.1
  obtain_dep ⟨κ', _, image⟩ := emb.1.1.2.2 κ source.cardinal_mem
  have critical := ultra.critical_l Z source family ownerκ reverse loc pre.1.2.2.2.2.1 parentModel target image
  exact fun x hx => critical.fixed x (bound x hx)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
