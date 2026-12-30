import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOverflow.PhalanxSuccessorCofinality
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

/-! # 后继扩张子超幂的内部共尾点

Jensen–Steel 引理 4.8 的后继步。保留施加前驱中的共尾函式和最短定义域。
共尾数低于临界点时运输原共尾图，共尾数高于临界点时编号原有限幂代表。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_cofinal_graph_image_l
    {ω c d X R Y S j s t η η' γ Γ : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (st : Rd_entry_d s t j) (ηη' : Rd_entry_d η η' j) (γΓ : Rd_entry_d γ Γ j) :
    Js_cofinal_map_d s η γ ↔ Js_cofinal_map_d t η' Γ := by
  let φ : Formula 1 3 := js_cofinal_map_m (.bound 2) (.bound 1) .newest
  let env (f a b : M.Domain) : Env M 3 :=
    ⟨Fin.cases b (Fin.cases a (fun _ => f)), fun _ => f⟩
  have read f a b : Formula.satisfies (env f a b) φ ↔ Js_cofinal_map_d f a b :=
    readₛ js_cofinal_map_sat_l Z.1 ..
  have move := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw tx ty mx my map φ (by simp -implicitDefEqProofs [φ])
    (by
      change Formula.IsDelta0 (js_cofinal_map_m (.bound 2) (.bound 1) (.newest : Term 3))
      exact .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (.existsMem _
        (.conj (rd_entry0_delta_l ..) (.mem ..))))) )
    (env s η γ) (env t η' Γ) (Fin.cases γΓ (Fin.cases ηη' (fun _ => st)))
  exact (read s η γ).symm.trans (move.trans (read t η' Γ))

private set_predicate Js_reindex_value_d / js_reindex_value_m (D e f z i y) in M :=
  ⟪(∃ a ∈ D, rd_entry0_sat_l(a, i, e) ∧ rd_entry0_sat_l(a, y, f)) ∨
    (¬ (∃ a ∈ D, rd_entry0_sat_l(a, i, e))) ∧ esp_eq(y, z)⟫

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
