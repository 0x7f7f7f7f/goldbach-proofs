import Conjectures.YesMetaSetTheory.JensenSteelShortExtenderCoverAndRepresentatives.PhalanxMeasureShortFactor
import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureUltrapowerCover

/-! # 同一短扩张子商中的旧 κ 子集

原节点上的正规测度同时确定有限支撑系统和普通商。把普通商覆盖中
实际出现的每个旧 κ 子集提回同一有限支撑商，并保留两个商的代表。
-/
namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 由 4.8 的同一测度及源内有限列界构造实际短扩张子商，并在 2.10 的
    旧 κ 子集覆盖中给出这份商里的原代表。 -/
theoremₛ js_phalanx_short_extender_cover_l
    {ω κ K X R K' Y R' L U P T B C c G p Q W e : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y R')
    (lim : M.IsLimitOrdinal κ) (closed : Rd_closed_d X)
    (measure : Js_phalanx_normal_measure_d X κ U)
    (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (hP : M.mem P X) (power : Source_d X κ P)
    (hT : M.mem T X) (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω κ T)
    (hB : M.mem B X) (powers : Source_d X T B)
    (hC : M.mem C X) (families : Source_d X B C)
    (raw : Dj_raw_d κ X U R c G p Q W) (collapse : Wc_iso_d Q W Y e) :
    ∃ F J O E A i H S q D V k,
      M.mem F X ∧ Em_source_d ω κ L X F ∧
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O E A i H S ∧ Di_limit_d A i H S q D V ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k D Q ∧
      (∀ d d' r r', Rd_entry_d d r k → Rd_entry_d d' r' k → (Rd_entry_d d d' V ↔ Rd_entry_d r r' W)) ∧
      Ea_subset_d ω κ X Y ∧ ∀ Z₀, M.mem Z₀ X → M.MemberSubset Z₀ κ →
        ∃ a f d g r, Ep_repr_d q a f d ∧ Js_measure_short_value_d ω X κ L a f g ∧
          Rd_entry_d g r p ∧ Rd_entry_d d r k ∧ Rd_entry_d r Z₀ e := by
  obtain_dep ⟨F, hF, family, rows⟩ := js_measure_short_family_l Z source measure hL succ
    hP power hT finite hB powers hC families
  have coherent := js_measure_short_coherence_l Z source source.cardinal_mem hL succ rows
  obtain_dep ⟨J, O, E, A, i, H, S, system⟩ := ep_system_exists_l Z source family coherent
  obtain_dep ⟨q, D, V, limit⟩ := di_limit_exists_l Z system.diagram
  have inside : M.MemberSubset X X := fun _ hx => hx
  obtain_dep ⟨ultra, press, tails⟩ := js_phalanx_short_ultrapower_normal_l Z source inside lim hP power measure
  obtain_dep ⟨k, bij, rel, read⟩ := js_measure_short_factor_l Z source hL succ ultra family rows system limit raw
  obtain_dep ⟨cover, subsets⟩ := js_phalanx_short_ultrapower_cover_l Z source target lim.1 closed
    ultra press tails raw collapse
  refine ⟨F, J, O, E, A, i, H, S, q, D, V, k, hF, family, system, limit, bij, rel, cover, ?_⟩
  intro Z₀ hZ sub
  obtain_dep ⟨g₀, r, _, _, g₀r, rZ⟩ := subsets Z₀ hZ sub
  obtain_dep ⟨d, hd, dr⟩ := bij.2 r (collapse.function.bound_l rZ).1
  obtain_dep ⟨_, a, _, f, _, _, _, _, _, _, repr⟩ := ep_repr_surjective_l Z family system limit hd
  obtain_dep ⟨g, value, gr⟩ := (read a f d r repr).mp dr
  exact ⟨a, f, d, g, r, repr, value, gr, dr, rZ⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
