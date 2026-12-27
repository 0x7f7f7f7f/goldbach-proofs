import Conjectures.YesMetaSetTheory.JensenSteelStationaryActiveCollapseAndRawValues.StackActivePoolPullback
import YesMetaZFC.SetTheory.LargeCardinal.Extender.BoundedRealization
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange

/-! # 主动短超幂有界部分的原始商

从同一平稳壳反射得到的坍塌载体嵌入实际原始超幂商。嵌入覆盖指定常值像的
全部成员，每个已送往目标的代表在原商中的求值与目标坍塌求值交换。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- Use the original raw quotient for the source application. An image node's
    target evaluation determines the image of its evaluation in the source
    collapse, and the latter represents the original quotient value. -/
theoremₛ js_active_pool_raw_pullback_l
    {X P Y T f ω κ ℓ K₀ N B E U ω' κ' ℓ' K₁ N' B' E' U' D' Q' Γ' v'
      L₀ X₀ R₀ RN C W c J O Z₀ A p G S q D₀ a₀ f₀ H : M.Domain}
    (factor : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X P Y T f) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (params : ∀ i : Fin 8, Rd_entry_d
      ([ω, κ, ℓ, K₀, N, B, E, U].get i) ([ω', κ', ℓ', K₁, N', B', E', U'].get i) f)
    (seq : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ℓ U) (seq' : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω' ℓ' U')
    (target : Eb_collapse_d ω' κ' ℓ' K₁ N' B' E' D' Q' Γ' v')
    (dY : M.mem D' Y) (qY : M.mem Q' Y) (gY : M.mem Γ' Y) (vY : M.mem v' Y)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ L₀ X₀ R₀) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ K₀ N RN)
    (common : ∀ n D g, M.mem n ω → Ep_space_d κ n D → Fn0_d D B g → (M.mem g X₀ ↔ M.mem g N))
    (hB : M.mem B X₀) (trans : M.TransitiveSet B) (family : Em_source_d ω κ ℓ X₀ E)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ ℓ X₀ E)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ ℓ X₀ R₀ E J O Z₀ A p G S) (limit : Di_limit_d A p G S q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c C W) (ff : Fn0_d D₀ X₀ f₀) (constant : Rs_const_d D₀ B f₀)
    (fv : Ep_repr_d q a₀ f₀ H) :
    ∃ D Q Γ v k, Eb_collapse_d ω κ ℓ K₀ N B E D Q Γ v ∧ Wf_rel_d D Q ∧
      Rd_entry_d D D' f ∧ Rd_entry_d Q Q' f ∧ Rd_entry_d Γ Γ' f ∧ Rd_entry_d v v' f ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) k Γ C ∧
      (∀ x a, Rd_entry_d x a k ↔ ∃ u, M.mem u D ∧ Rd_entry_d u x v ∧ Eb_value_d q u a) ∧
      (∀ a, Rd_entry_d a H W ↔ ∃ x, M.mem x Γ ∧ Rd_entry_d x a k) ∧
      (∀ x y a b, Rd_entry_d x a k → Rd_entry_d y b k → (M.mem x y ↔ Rd_entry_d a b W)) ∧
      (∀ x a, Rd_entry_d x a k → ∀ b, Rd_entry_d b a W ↔ ∃ y, M.mem y x ∧ Rd_entry_d y b k) ∧
      ∀ u u' a x', Rd_entry_d u u' f → Eb_value_d q u a → Rd_entry_d u' x' v' →
        ∃ x, Rd_entry_d u x v ∧ Rd_entry_d x a k ∧ Rd_entry_d x x' f := by
  obtain_dep ⟨cx, RX, cy, RY, sx, sy, map⟩ := factor
  obtain_dep ⟨D, Q, Γ, v, owned, wf, dd, qq, gg, vv, edges⟩ :=
    js_active_pool_pullback_l (ZFC.models_zf_l V) sx sy map tx ty params seq seq' target dY qY gY vY
  obtain_dep ⟨_, _, _, _, _, k, inject, eval, covers, member, predecessor⟩ :=
    Eb_collapse_d.raw_l V source owner common hB trans family coherent system limit model ff constant fv owned
  have fn : Fn0_d D Γ v := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, collapse, _⟩ := owned
    exact collapse.function
  have fn' : Fn0_d D' Γ' v' := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, collapse, _⟩ := target
    exact collapse.function
  refine ⟨D, Q, Γ, v, k, owned, wf, dd, qq, gg, vv, inject, eval, covers, member, predecessor, ?_⟩
  intro u u' a x' uu value edge'
  have uD := ((map.s0_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))).mem_l (ZF.modelsKP (ZFC.models_zf_l V)) sx sy uu dd).mpr (fn'.bound_l edge').1
  obtain_dep ⟨x, xΓ, ux⟩ := fn.2.1 u uD
  have xX := tx Γ (map.inject.1.input_mem_of_pairMember gg) x xΓ
  obtain_dep ⟨y, _, xy⟩ := map.inject.1.2.2 x xX
  have uy := (edges u u' x y uu xy).2.mp ux
  have eq := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fn').1.2 u' y x' uy edge'
  exact ⟨x, ux, (eval x a).mpr ⟨u, uD, ux, value⟩, eq ▸ xy⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
