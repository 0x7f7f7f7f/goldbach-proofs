import Conjectures.YesMetaSetTheory.JensenSteelShortExtenderCoverAndRepresentatives.PhalanxInternalSuccessorNumbering
import Conjectures.YesMetaSetTheory.JensenSteelShortExtenderCoverAndRepresentatives.PhalanxMeasureShortFactor
import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureUltrapowerCover

/-! # 原 κ⁺ 以下的实际单坐标代表

把原内部 κ⁺ 以下的每个序数看作拥有原编号的传递集合。由同一短超幂对
原 κ 子集的覆盖，在坍塌目标内重建这些序数。原关系因子把实际坍塌和
每一项普通测度代表送回同一个有限坐标商。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原内部 κ⁺ 以下的每个序数在同一个短商中有只用 κ 的实际代表。
    短商的坍塌图是原关系同构与普通测度坍塌的复合。 -/
theoremₛ js_phalanx_short_successor_representatives_l
    {ω κ ν A δ β K N R J X S K' Y T L U P c G p Q W e F J₀ O E B j H S₀ q C V : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K N R) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X S)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y T)
    (oδ : M.IsOrdinal δ) (full : Ja_value_d A δ N) (acc : Ra_acceptable_d (ZF.modelsKP Z) A δ)
    (hβ : M.mem β δ) (short : Ja_value_d A β X) (height : Ra_height_d ν X)
    (next : Js_internal_cardinal_successor_d Z N κ ν) (lim : M.IsLimitOrdinal κ)
    (measure : Js_phalanx_normal_measure_d N κ U) (hP : M.mem P N) (power : Source_d N κ P)
    (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (raw : Dj_raw_d κ X U S c G p Q W) (collapse : Wc_iso_d Q W Y e)
    (family : Em_source_d ω κ L X F)
    (rows : ∀ n a V₀ D, M.mem n ω → Fn0_d n L a → Rd_entry_d a V₀ F → Ep_space_d κ n D →
      Js_measure_component_d X κ L n a U D V₀)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X S F J₀ O E B j H S₀) (limit : Di_limit_d B j H S₀ q C V) :
    ∃ k e', M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C Q ∧ Wc_iso_d C V Y e' ∧
      (∀ D α, Rd_entry_d D α e' ↔ ∃ r, Rd_entry_d D r k ∧ Rd_entry_d r α e) ∧
      ∀ α, M.mem α ν →
        ∃ w n a D f u g r, M.mem α Y ∧ M.mem w N ∧ M.mem w Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) w α κ ∧
          M.mem n ω ∧ Fn0_d n L a ∧
          (∀ i y, Rd_entry_d i y a → y = κ) ∧ Ep_space_d κ n D ∧ M.mem f X ∧ Fn0_d D X f ∧
          Ep_repr_d q a f u ∧ Js_measure_short_value_d ω X κ L a f g ∧
          Rd_entry_d g r p ∧ Rd_entry_d u r k ∧ Rd_entry_d r α e ∧ Rd_entry_d u α e' := by
  obtain_dep ⟨oν, κν, νN, card, numbering⟩ := js_phalanx_internal_successor_numbering_l Z owner next
  have included := ja_value_mono_l (ZF.models_kpi_l Z) (oδ.transitive β hβ) short full
  have large := js_phalanx_no_small_injection_l Z owner oν νN card κ κν
  have capture D (hDN : M.mem D N) (sub : M.MemberSubset D κ) : M.mem D X :=
    ra_acceptable_initial_subset_l Z oδ full acc hβ short lim.1 source.cardinal_mem νN
      (fun x hx => ((height x).mp hx).1) large hDN sub
  obtain_dep ⟨ultra, press, tails⟩ := js_phalanx_short_ultrapower_normal_l Z owner included lim hP power measure
  have closed := (ja_value_closed_l (ZF.models_kpi_l Z) (oδ.mem hβ) short).1
  obtain_dep ⟨coverXY, _⟩ := js_phalanx_short_ultrapower_cover_l Z source target lim.1 closed
    ultra press tails raw collapse
  have coverNX := ea_subset_cover_l Z owner source lim.1 capture
    (fun _ _ D _ _ _ hDX => included D hDX)
  have coverNY := coverNX.trans_l coverXY
  obtain_dep ⟨k, bij, rel, read⟩ := js_measure_short_factor_l Z source hL succ ultra family rows system limit raw
  have fk := fn0_of_function_l (ZF.modelsKP Z) bij.1.1
  obtain_dep ⟨e', comp⟩ := cp0_exists_l (ZF.modelsKP Z) fk collapse.function
  have composed D α : Rd_entry_d D α e' ↔ ∃ r, Rd_entry_d D r k ∧ Rd_entry_d r α e :=
    comp.entry_l fk collapse.function
  have iso : Wc_iso_d C V Y e' := by
    refine ⟨collapse.transitive, comp.1, ?_, ?_, ?_⟩
    · intro α hαY
      obtain_dep ⟨r, hr, rα⟩ := collapse.onto α hαY
      obtain_dep ⟨D, hDC, dr⟩ := bij.2 r hr
      exact ⟨D, hDC, (composed D α).mpr ⟨r, dr, rα⟩⟩
    · intro D _ D' _ α hα dα d'α
      obtain_dep ⟨r, dr, rα⟩ := (composed D α).mp dα
      obtain_dep ⟨s, d's, sα⟩ := (composed D' α).mp d'α
      have eq := collapse.injective r (fk.bound_l dr).2 s (fk.bound_l d's).2 α hα rα sα
      exact bij.1.2 D D' s (eq ▸ dr) d's
    · intro D _ D' _ α hα γ hγ dα d'γ
      obtain_dep ⟨r, dr, rα⟩ := (composed D α).mp dα
      obtain_dep ⟨s, d's, sγ⟩ := (composed D' γ).mp d'γ
      exact (rel D D' r s dr d's).trans
        (collapse.member r (fk.bound_l dr).2 s (fk.bound_l d's).2 α hα γ hγ rα sγ)
  have model := (rp_model0_iff_l (ZF.modelsKP Z)).mp raw.2.2.2
  refine ⟨k, e', bij, iso, composed, ?_⟩
  intro α hα
  obtain_dep ⟨w, hwN, index⟩ := numbering α hα
  have hαN := owner.transitive ν νN α hα
  obtain ⟨hαY, hwY⟩ := js_phalanx_small_transitive_cover_l Z owner target coverNY lim.1
    (oν.mem hα).transitive hαN hwN index
  obtain_dep ⟨r, hr, rα⟩ := collapse.onto α hαY
  obtain_dep ⟨g, gr⟩ := (model.map.range r).mp hr
  have hg := (raw.2.2.1 g).mp (model.map.projection.input_mem_of_pairMember gr)
  obtain_dep ⟨n, a, D, f, hn, haI, ha, space, hfX, hf, pull, atκ⟩ :=
    js_measure_short_singleton_read_l Z source hL succ hg.1 hg.2
  obtain_dep ⟨u, _, repr⟩ := ep_repr_exists_l Z family system limit ((system.indices a).mpr haI)
    ha space hfX hf
  have ur := (read a f u r repr).mpr ⟨g, pull, gr⟩
  exact ⟨w, n, a, D, f, u, g, r, hαY, hwN, hwY, index, hn, ha, atκ, space, hfX, hf, repr, pull, gr, ur, rα,
    (composed u α).mpr ⟨r, ur, rα⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
