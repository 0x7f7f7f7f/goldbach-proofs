import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxOwnerPowers
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ActivityRead
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement

/-! # Identifying the payload at the critical successor

The predecessor and target of the actual right successor determine the
extender ultrapower. Its critical ordinal identifies the critical point
of the payload by uniqueness of the first moved ordinal of the graph.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Read the original extender of an actual successor whose graph has a
    certified critical point. Retain the internal source and collapsed
    ultrapower of this very row. -/
theoremₛ js_local_core_right_active_payload_l
    {ω Q i k s b a q e p X P κ κImage : M.Domain}
    (sources : ∀ v c, Rd_entry_d v c Q → It_source_d Z ω c)
    (literal : ∀ v c, Rd_entry_d v c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (ownerRow : Rd_entry_d i b Q) (parentRow : Rd_entry_d k a Q) (tipRow : Rd_entry_d s q Q)
    (parentModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) a X P) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X e κ κImage)
    (active : It_active_d Z ω b a q e p) :
    ∃ ℓ F K Y S, It_payload_d p κ ℓ F ∧ M.mem κ ℓ ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X P ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) q Y S ∧ M.TransitiveSet Y ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ F a q e := by
  have operation := active
  obtain_dep ⟨η, ℓ, F, _, _, _, _, payload, _⟩ := operation
  obtain_dep ⟨O, R, _, ownerModel, owner⟩ := (sources i b ownerRow).mem_l Z (literal i b ownerRow)
  obtain_dep ⟨X₀, P₀, _, parentModel₀, parent⟩ := (sources k a parentRow).mem_l Z (literal k a parentRow)
  obtain ⟨sameX, sameP⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) parentModel₀.1 parentModel.1
  subst X₀ P₀
  obtain_dep ⟨Y, S, target, ty⟩ := literal s q tipRow
  obtain_dep ⟨loc, agree, ultra⟩ := active.read_l Z owner parent ownerModel parentModel target ty payload
  have oη := (loc.ordinals_l (ZF.modelsKP Z) owner.transitive owner.code).1
  obtain_dep ⟨_, ηO, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  have ηℓ : M.mem η ℓ := pre.1.2.2.2.2.1
  obtain_dep ⟨_, ownerη⟩ := owner.rebase_l ηO (oη.transitive ω pre.1.2.2.1)
    (sc_ordinal_small_l Z owner.omega owner.transitive ownerModel owner.theory ηO oη)
  obtain_dep ⟨K, source⟩ := agree.subset_l.alphabet_l Z ownerη parent oη
  have reverse : Ea_agree_d ω η X O := fun n B C hn space sub => (agree n B C hn space sub).symm
  have powers := js_phalanx_owner_finite_powers_l Z owner loc
  have family := (loc.measures_l Z owner.omega (ownerη.read_source_l Z) ownerη.code ownerη.theory powers).transfer_l agree
  have map := ultra.elementary_l Z parentModel.1 target.1
  obtain_dep ⟨ηImage, _, image⟩ := map.1.1.2.2 η source.cardinal_mem
  have payloadCrit := ultra.critical_l Z source family ownerη reverse loc ηℓ parentModel target image
  have equal : η = κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) payloadCrit.ordinal critical.ordinal with same | lt | gt
    · exact same
    · exact (payloadCrit.moved (map.1.1.1.2 η η ηImage (critical.fixed η lt) payloadCrit.image)).elim
    · exact (critical.moved (map.1.1.1.2 κ κ κImage (payloadCrit.fixed κ gt) critical.image)).elim
  subst η
  exact ⟨ℓ, F, K, Y, S, payload, ηℓ, source, target, ty, ultra⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
