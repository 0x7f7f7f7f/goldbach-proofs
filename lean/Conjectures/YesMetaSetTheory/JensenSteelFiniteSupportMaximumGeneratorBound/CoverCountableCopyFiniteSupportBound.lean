import Conjectures.YesMetaSetTheory.JensenSteelFiniteSupportMaximumGeneratorBound.CoverCountableCopyUnseenGeneratorBounds
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! # §5.22: the maximum coordinate of an actual finite support -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

def Js_finite_support_maximum_d (L a n ξ : M.Domain) : Prop :=
  M.IsOrdinal ξ ∧ M.mem ξ L ∧
  (∃ i, M.mem i n ∧ Rd_entry_d i ξ a) ∧
  ∀ i v, M.mem i n → Rd_entry_d i v a → v = ξ ∨ M.mem v ξ

include Z in
/-- Form the range of a nonempty internal finite support and take its
    maximum in the ordinal ordering. -/
theoremₛ js_support_maximum_l
    {ω n L a : M.Domain}
    (hw : M.IsOmega ω) (hn : M.mem n ω) (hL : M.IsOrdinal L)
    (ha : Fn0_d n L a) (nonempty : ∃ i v, Rd_entry_d i v a) :
    ∃ ξ, Js_finite_support_maximum_d L a n ξ := by
  obtainₛ D, hd := ⟪v ∈ L | ∃ i ∈ n, rd_entry0_sat_l(i, v, a)⟫ using (kp_pair_l (ZF.modelsKP Z))
  let φ : BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  let ρ : Env M 1 := ⟨fun _ => a, fun _ => a⟩
  have sat i v : φ.denote ρ i v ↔ Rd_entry_d i v a :=
    readₛ rd_entry0_sat_l Z.1 ..
  have read v : M.mem v D ↔ ∃ i, M.mem i n ∧ Rd_entry_d i v a := by
    refine ⟨fun hv => ((hd v).mp hv).2, ?_⟩
    rintro ⟨i, hi, hv⟩
    exact (hd v).mpr ⟨(ha.bound_l hv).2, i, hi, hv⟩
  have finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω n := ⟨n, hn, ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z))
    (source := n) (fun _ h => h)⟩
  have finiteD := ZF.finite_defined_image_l (kp_pair_l (ZF.modelsKP Z)) Z hw finite φ ρ
    (fun i hi => (ha.2.1 i hi).imp fun v hv => (sat i v).mpr hv.2)
    (fun i _ v w hv hw => (fn0_function_l (ZF.modelsKP Z) ha).1.2 i v w ((sat i v).mp hv) ((sat i w).mp hw))
    (fun v => (read v).trans (exists_congr fun i => and_congr_right fun _ => (sat i v).symm))
  obtain_dep ⟨i, v, iv⟩ := nonempty
  have hv := (read v).mpr ⟨i, (ha.bound_l iv).1, iv⟩
  obtain_dep ⟨ξ, hξ, max⟩ := ZF.finite_max_l (kp_pair_l (ZF.modelsKP Z)) Z hw hL finiteD
    (fun x hx => ((hd x).mp hx).1) ⟨v, hv⟩
  have ξL := ((hd ξ).mp hξ).1
  exact ⟨ξ, hL.mem ξL, ξL, (read ξ).mp hξ,
    fun i v hi iv => (max v ((read v).mpr ⟨i, hi, iv⟩)).elim Or.inr Or.inl⟩

/-- Read the finite support of an actual representative before applying
    an ordinal-image rule at its maximum. -/
theoremₛ js_generator_bound_of_nonempty_support_l
    {ω κ L X R F J O Z₀ A p T S q C W j a f η θ : M.Domain}
    (hw : M.IsOmega ω) (hL : M.IsOrdinal L) (hθ : M.IsOrdinal θ)
    (family : Em_source_d ω κ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O Z₀ A p T S)
    (limit : Di_limit_d A p T S q C W)
    (repr : Ep_repr_d q a f η) (nonempty : ∃ i v, Rd_entry_d i v a)
    (gen : Je_generator_d κ X L j η)
    (coordinates : ∀ i v, Rd_entry_d i v a → M.mem v θ)
    (image : ∀ n ξ, Js_finite_support_maximum_d L a n ξ →
      M.mem ξ η → Je_ordinal_image_d κ X j ξ η) :
    M.mem η θ := by
  obtain_dep ⟨_, n, hn, ha, _⟩ := repr.source_l Z family system limit
  obtain_dep ⟨ξ, maximum⟩ := js_support_maximum_l Z hw hn hL ha nonempty
  obtain_dep ⟨i, _, iξ⟩ := maximum.2.2.1
  have ξθ := coordinates i ξ iξ
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) maximum.1 (hL.mem gen.1) with eq | below | above
  · exact eq ▸ ξθ
  · exact (gen.2.2 ⟨ξ, below, image n ξ maximum below⟩).elim
  · exact hθ.transitive ξ ξθ η above

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
