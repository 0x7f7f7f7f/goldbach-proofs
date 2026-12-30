import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingStabilizationLeastMeasure
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxMeasureUltrapowerNormal
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure Js_order_zero_rep_m (X μ : M.Domain) where
  graph : M.Domain
  member : M.mem graph X
  function : Fn0_d μ X graph

noncomputable def Js_order_zero_atom_d (X μ U : M.Domain)
    (R : M.Domain → M.Domain → Prop) (f g : Js_order_zero_rep_m X μ) : Prop :=
  ∃ A, M.mem A U ∧ ∀ ξ, M.mem ξ A →
    ∃ x y, Rd_entry_d ξ x f.graph ∧ Rd_entry_d ξ y g.graph ∧ R x y

noncomputable abbrev Js_order_zero_eq_d (X μ U : M.Domain)
    (f g : Js_order_zero_rep_m X μ) : Prop :=
  Js_order_zero_atom_d X μ U Eq f g

noncomputable abbrev Js_order_zero_mem_d (X μ U : M.Domain)
    (f g : Js_order_zero_rep_m X μ) : Prop :=
  Js_order_zero_atom_d X μ U M.mem f g

include Z in
noncomputable def js_order_zero_setoid_l {X μ U : M.Domain}
    (hU : Sf_ultra_d X μ U) : Setoid (Js_order_zero_rep_m X μ) where
  r f g := Js_order_zero_eq_d X μ U f g
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro f
      refine ⟨μ, hU.base.top, ?_⟩
      intro ξ hξ
      obtain ⟨x, hx⟩ := f.function.2.1 ξ hξ
      exact ⟨x, x, hx.2, hx.2, rfl⟩
    · intro f g h
      obtain ⟨A, hA, h⟩ := h
      refine ⟨A, hA, ?_⟩
      intro ξ hξ
      obtain ⟨x, y, hx, hy, hxy⟩ := h ξ hξ
      exact ⟨y, x, hy, hx, hxy.symm⟩
    · intro f g h fgh hgh
      obtain ⟨A, hA, ha⟩ := fgh
      obtain ⟨B, hB, hb⟩ := hgh
      obtain ⟨C, hC, hCA, hCB⟩ := hU.base.meet A B hA hB
      refine ⟨C, hC, ?_⟩
      intro ξ hξ
      obtain ⟨x, y, hx, gy, hxy⟩ := ha ξ (hCA ξ hξ)
      obtain ⟨y', z, gy', hz, hyz⟩ := hb ξ (hCB ξ hξ)
      have same : y = y' := (fn0_function_l (ZF.modelsKP Z) g.function).1.2 ξ y y' gy gy'
      exact ⟨x, z, hx, hz, hxy.trans (same.trans hyz)⟩

include Z in
noncomputable abbrev Js_order_zero_raw_m {X μ U : M.Domain}
    (hU : Sf_ultra_d X μ U) :=
  Quotient (js_order_zero_setoid_l Z hU)

include Z in
noncomputable def js_order_zero_class_l {X μ U : M.Domain}
    (hU : Sf_ultra_d X μ U) (f : Js_order_zero_rep_m X μ) :
    Js_order_zero_raw_m Z hU :=
  Quotient.mk _ f

include Z in
theoremₛ js_order_zero_class_eq_l {X μ U : M.Domain}
    (hU : Sf_ultra_d X μ U) (f g : Js_order_zero_rep_m X μ) :
    js_order_zero_class_l Z hU f = js_order_zero_class_l Z hU g ↔
      Js_order_zero_eq_d X μ U f g :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := js_order_zero_setoid_l Z hU) h⟩

theoremₛ js_order_zero_const_exists_l
    {ω μ K X R : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hμ : M.mem μ X) {x : M.Domain} (hx : M.mem x X) :
    ∃ f : Js_order_zero_rep_m X μ,
      ∀ ξ, M.mem ξ μ → Rd_entry_d ξ x f.graph := by
  obtain_dep ⟨c, model⟩ := owner.code
  obtain_dep ⟨f, B, hf, hB, ff, fs⟩ := sc_constant_l Z owner.omega owner.transitive
    model owner.theory hμ hx
  refine ⟨⟨f, hf, ff.mono_target_l (owner.transitive B hB)⟩, ?_⟩
  intro ξ hξ
  exact (fs ξ x).mpr ⟨hξ, rfl⟩

theoremₛ js_order_zero_identity_exists_l
    {ω μ K X R : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hμ : M.mem μ X) :
    ∃ id : Js_order_zero_rep_m X μ,
      ∀ ξ, M.mem ξ μ → Rd_entry_d ξ ξ id.graph := by
  obtain_dep ⟨c, model⟩ := owner.code
  obtain_dep ⟨f, hf, ff, fs⟩ := sc_identity_l Z owner.omega owner.transitive
    model owner.theory hμ
  refine ⟨⟨f, hf, ff.mono_target_l (owner.transitive μ hμ)⟩, ?_⟩
  intro ξ hξ
  exact (fs ξ ξ).mpr ⟨hξ, rfl⟩

theoremₛ js_collapsing_order_zero_ultrapower_map_l
    {ω μ K X R P U : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (limμ : M.IsLimitOrdinal μ) (hP : M.mem P X)
    (power : Source_d X μ P)
    (measure : Js_phalanx_normal_measure_d X μ U) :
    ∃ (ultra : Sf_ultra_d X μ U) (id : Js_order_zero_rep_m X μ),
      (∀ ξ, M.mem ξ μ → Rd_entry_d ξ ξ id.graph) ∧
      (∀ f : Js_order_zero_rep_m X μ,
        Js_order_zero_mem_d X μ U f id ↔
          ∃ x, M.mem x μ ∧ ∃ c : Js_order_zero_rep_m X μ,
            (∀ ξ, M.mem ξ μ → Rd_entry_d ξ x c.graph) ∧
            js_order_zero_class_l Z ultra f = js_order_zero_class_l Z ultra c) ∧
      (∀ x, M.mem x μ → ∃ V, M.mem V U ∧
        ∀ ξ, M.mem ξ V → M.mem x ξ) := by
  obtain ⟨hμ, hU, normal⟩ := measure
  obtain ⟨ultra, press, tails⟩ :=
    js_phalanx_short_ultrapower_normal_l Z (N := X) (X := X) owner
      (included := fun _ h => h)
      limμ hP power ⟨hμ, hU, normal⟩
  obtain ⟨id, hid⟩ := js_order_zero_identity_exists_l Z owner hμ
  refine ⟨ultra, id, hid, ?_, tails⟩
  intro f
  constructor
  · rintro ⟨A, hA, all⟩
    have reg : ∀ i y, M.mem i A → Rd_entry_d i y f.graph → M.mem y i := by
      intro i y hi hiy
      obtain ⟨x', y', hix, hiy', hmem⟩ := all i hi
      have hiμ := ultra.base.bounds A hA i hi
      have sameY : y' = i :=
        (fn0_function_l (ZF.modelsKP Z) id.function).1.2 i y' i hiy' (hid i hiμ)
      have sameX : x' = y :=
        (fn0_function_l (ZF.modelsKP Z) f.function).1.2 i x' y hix hiy
      simpa [sameX, sameY] using hmem
    obtain ⟨x, V, hx, hV, val⟩ := press A f.graph hA f.member f.function reg
    obtain ⟨c, hc⟩ := js_order_zero_const_exists_l Z owner hμ
      (owner.transitive μ hμ x hx)
    refine ⟨x, hx, c, hc, ?_⟩
    apply (js_order_zero_class_eq_l Z ultra f c).mpr
    refine ⟨V, hV, ?_⟩
    intro ξ hξ
    exact ⟨x, x, val ξ hξ, hc ξ (ultra.base.bounds V hV ξ hξ), rfl⟩
  · rintro ⟨x, hx, c, hc, hclass⟩
    have hfc : Js_order_zero_eq_d X μ U f c :=
      (js_order_zero_class_eq_l Z ultra f c).mp hclass
    obtain ⟨A, hA, ha⟩ := hfc
    obtain ⟨V, hV, hVx⟩ := tails x hx
    obtain ⟨W, hW, hWA, hWV⟩ := ultra.base.meet A V hA hV
    refine ⟨W, hW, ?_⟩
    intro ξ hξ
    have hξμ := ultra.base.bounds W hW ξ hξ
    obtain ⟨y, z, hfy, hcz, hyz⟩ := ha ξ (hWA ξ hξ)
    have hcx := hc ξ hξμ
    have sameZ : z = x :=
      (fn0_function_l (ZF.modelsKP Z) c.function).1.2 ξ z x hcz hcx
    exact ⟨y, ξ, hfy, hid ξ hξμ,
      (hyz.trans sameZ).symm ▸ hVx ξ (hWV ξ hξ)⟩

theoremₛ js_collapsing_order_zero_critical_seed_l
    {ω μ K X R P U : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (limμ : M.IsLimitOrdinal μ) (hP : M.mem P X)
    (power : Source_d X μ P)
    (measure : Js_phalanx_normal_measure_d X μ U) :
    ∃ (ultra : Sf_ultra_d X μ U) (id : Js_order_zero_rep_m X μ),
      (∀ ξ, M.mem ξ μ → Rd_entry_d ξ ξ id.graph) ∧
      (∀ f : Js_order_zero_rep_m X μ,
        Js_order_zero_mem_d X μ U f id ↔
          ∃ x, M.mem x μ ∧ ∃ c : Js_order_zero_rep_m X μ,
            (∀ ξ, M.mem ξ μ → Rd_entry_d ξ x c.graph) ∧
            js_order_zero_class_l Z ultra f = js_order_zero_class_l Z ultra c) ∧
      (∀ x y cx cy, M.mem x μ → M.mem y μ →
        (∀ ξ, M.mem ξ μ → Rd_entry_d ξ x cx.graph) →
        (∀ ξ, M.mem ξ μ → Rd_entry_d ξ y cy.graph) →
        js_order_zero_class_l Z ultra cx = js_order_zero_class_l Z ultra cy → x = y) ∧
      (∀ x y cx cy, M.mem x μ → M.mem y μ →
        (∀ ξ, M.mem ξ μ → Rd_entry_d ξ x cx.graph) →
        (∀ ξ, M.mem ξ μ → Rd_entry_d ξ y cy.graph) →
        M.mem x y → Js_order_zero_mem_d X μ U cx cy) := by
  obtain ⟨ultra, id, hid, seed, _tails⟩ :=
    js_collapsing_order_zero_ultrapower_map_l Z owner limμ hP power measure
  refine ⟨ultra, id, hid, seed, ?_, ?_⟩
  · intro x y cx cy hx hy hcx hcy hclass
    have hxy : Js_order_zero_eq_d X μ U cx cy :=
      (js_order_zero_class_eq_l Z ultra cx cy).mp hclass
    obtain ⟨A, hA, all⟩ := hxy
    obtain ⟨ξ, hξ⟩ := ultra.proper A hA
    have hξμ := ultra.base.bounds A hA ξ hξ
    obtain ⟨x', y', hx', hy', same⟩ := all ξ hξ
    have sameX : x' = x :=
      (fn0_function_l (ZF.modelsKP Z) cx.function).1.2 ξ x' x hx' (hcx ξ hξμ)
    have sameY : y' = y :=
      (fn0_function_l (ZF.modelsKP Z) cy.function).1.2 ξ y' y hy' (hcy ξ hξμ)
    exact sameX.symm.trans (same.trans sameY)
  · intro x y cx cy hx hy hcx hcy hxy
    refine ⟨μ, ultra.base.top, ?_⟩
    intro ξ hξ
    exact ⟨x, y, hcx ξ hξ, hcy ξ hξ, hxy⟩

def Js_collapsing_selected_order_zero_row_d
    (ω ν δ X rows rowIndex point row extenderCode measureCode : M.Domain) : Prop :=
  M.mem point δ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν point ∧
    Js_current_order_zero_row_tag_d rows rowIndex row point extenderCode ∧
    rowIndex = point ∧
    Em_source_d ω point rowIndex X extenderCode ∧
    Js_phalanx_normal_measure_d X point measureCode ∧
    ∀ earlier, M.mem earlier point → ¬ ∃ row' extenderCode',
      M.mem earlier δ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν earlier ∧
      Js_current_order_zero_row_tag_d rows rowIndex row' earlier extenderCode'

theoremₛ js_collapsing_stabilization_ultrapower_step_l
    {ω ν δ X rows rowIndex point row extenderCode measureCode : M.Domain}
    (selected : Js_collapsing_selected_order_zero_row_d Z ω ν δ X rows rowIndex
      point row extenderCode measureCode)
    (fullSource : ∃ K P R, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω point K X R ∧ M.mem P X ∧
      Source_d X point P ∧ M.IsLimitOrdinal point) :
    ∃ (K P R : M.Domain) (ultra : Sf_ultra_d X point measureCode)
      (id : Js_order_zero_rep_m X point),
      Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω point K X R ∧ M.mem P X ∧
      Source_d X point P ∧ M.IsLimitOrdinal point ∧
      (∀ ξ, M.mem ξ point → Rd_entry_d ξ ξ id.graph) ∧
      (∀ f : Js_order_zero_rep_m X point,
        Js_order_zero_mem_d X point measureCode f id ↔
          ∃ x, M.mem x point ∧ ∃ c : Js_order_zero_rep_m X point,
            (∀ ξ, M.mem ξ point → Rd_entry_d ξ x c.graph) ∧
            js_order_zero_class_l Z ultra f = js_order_zero_class_l Z ultra c) := by
  obtain ⟨K, P, R, owner, hP, power, lim⟩ := fullSource
  obtain ⟨_, _, _, _, _, measure, _⟩ := selected
  obtain ⟨ultra, id, hid, seed, _tails⟩ :=
    js_collapsing_order_zero_ultrapower_map_l Z owner lim hP power measure
  exact ⟨K, P, R, ultra, id, owner, hP, power, lim, hid, seed⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
