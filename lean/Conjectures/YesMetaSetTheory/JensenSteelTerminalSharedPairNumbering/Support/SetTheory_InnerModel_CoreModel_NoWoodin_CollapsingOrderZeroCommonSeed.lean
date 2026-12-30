import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSingletonSeedReadback
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Coordinates


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private noncomputable def js_order_zero_seed_test : Delta0UnarySchema 2 where
  code := closedₛ (Formula.existsMem (.bound 2)
    (rd_entry0_m (.bound 2) .newest (.bound 1)))
  delta0 := by
    rw [Definitional.ClosedFormula.erase_of_open]
    exact .existsMem _ (rd_entry0_delta_l ..)

private theoremₛ js_order_zero_seed_test_read_l
    (hZF : M.Models ZF) {z A s D : M.Domain} :
    js_order_zero_seed_test.toUnarySchema.denote
      ⟨Fin.cases z (fun _ => A), fun _ => D⟩ s ↔
      ∃ x, M.mem x A ∧ Rd_entry_d z x s := by
  simp only [js_order_zero_seed_test, schema_eval, Formula.satisfies_existsMem_iff,
    rd_entry0_sat_l hZF.1] <;> rfl

/-- The image of a selected-measure set under the singleton section is measured
in the actual component of the extender derived from the same embedding. -/
theoremₛ js_order_zero_singleton_seed_image_actual_l
    {ω μ K X R L F A₀ Y B₀ j k S U q : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hY : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀ Y B₀ j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (hL : M.MemberSubset L k) (hSY : M.MemberSubset S Y)
    (hF : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j μ L S F)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (hU : M.mem U X) (derived : Ed_filter_d (kp_pair_l (ZF.modelsKP Z)) j μ μ U)
    (hq : Fn0_d μ data.D q)
    (seedSection : ∀ x, M.mem x μ → ∃ s, M.mem s data.D ∧
      Rd_entry_d x s q ∧ Rd_entry_d s x data.π) :
    ∀ A, M.mem A U → ∃ B, M.mem B data.V ∧ ∀ s, M.mem s B ↔
      ∃ x, M.mem x A ∧ Rd_entry_d x s q := by
  intro A hAU
  have hj : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, e⟩ := emb
    exact e.1.1
  have hAX : M.mem A X := owner.transitive U hU A hAU
  obtain_dep ⟨A', _, hjA⟩ := hj.2.2 A hAX
  have hAμ : M.MemberSubset A μ := ((derived A).mp hAU).1
  have hμA' := (ed_filter_member_l (kp_pair_l (ZF.modelsKP Z)) hj.1 derived hAμ hjA).mp hAU
  have hωμ := ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega emb owner.transitive hY crit
  have h1μ := crit.ordinal.transitive ω hωμ data.one data.one_mem
  have h0μ := crit.ordinal.transitive data.one h1μ data.zero data.zero_mem
  have hDX := owner.space_mem_l Z data.one_mem data.space
  obtain_dep ⟨D', _, hjD⟩ := hj.2.2 data.D hDX
  obtain_dep ⟨haS, n, D₀, ha, hD₀, component⟩ := (hF.2.2 data.a data.V).mp data.measure
  have sameN := ha.domain_eq_l Z.1 data.support
  subst n
  have sameD := Z.1.eq_of_same_members D₀ data.D
    (fun s => (hD₀ s).trans (data.space s).symm)
  subst D₀
  have haD' := es_seed_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega emb owner.transitive hY
    (crit.fixed data.one h1μ) crit.image hjD data.space hL (hSY data.a haS) data.support
  let ρ : Env M 2 := ⟨Fin.cases data.zero (fun _ => A), fun _ => data.D⟩
  let η : Env M 2 := ⟨Fin.cases data.zero (fun _ => A'), fun _ => D'⟩
  have hρ : ∀ i, M.mem (ρ.bound i) X :=
    Fin.cases (owner.transitive μ owner.cardinal_mem data.zero h0μ) (fun _ => hAX)
  obtain_dep ⟨_, sourceModel⟩ := owner.code
  obtain_dep ⟨B, hBX, readB⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive sourceModel owner.theory
      js_order_zero_seed_test.toUnarySchema js_order_zero_seed_test.delta0 ρ hρ hDX
  have hBV := (ed_value_delta_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega emb owner.transitive hY hjD haD'
    component js_order_zero_seed_test ρ η (Fin.cases (crit.fixed data.zero h0μ) (fun _ => hjA))
    hBX readB).mpr ((js_order_zero_seed_test_read_l Z).mpr ⟨μ, hμA', data.support_zero⟩)
  refine ⟨B, hBV, fun s => ?_⟩
  have spec : M.mem s B ↔ M.mem s data.D ∧
      ∃ x, M.mem x A ∧ Rd_entry_d data.zero x s :=
    (readB s).trans (and_congr_right fun _ => js_order_zero_seed_test_read_l Z)
  constructor
  · intro hs
    obtain_dep ⟨hsD, x, hxA, hsx⟩ := spec.mp hs
    obtain_dep ⟨t, _, hxt, htx⟩ := seedSection x (hAμ x hxA)
    have same := data.projection_injective s t x
      ((data.projection_read s x).mpr ⟨hsD, hsx⟩) htx
    exact ⟨x, hxA, same.symm ▸ hxt⟩
  · rintro ⟨x, hxA, hxs⟩
    obtain_dep ⟨t, _, hxt, htx⟩ := seedSection x (hAμ x hxA)
    have same := (fn0_function_l (ZF.modelsKP Z) hq).1.2 x s t hxs hxt
    subst t
    exact spec.mpr ⟨((data.projection_read s x).mp htx).1, x, hxA,
      ((data.projection_read s x).mp htx).2⟩

/-- Feed the derived seed image into the selected order-zero ultrapower. -/
theoremₛ js_collapsing_selected_order_zero_singleton_support_stage_common_seed_l
    {ω ν δ X R rows row μ F₀ F U K P L c d f S A₀ Y B₀ j k : M.Domain}
    (selected : Js_collapsing_selected_order_zero_row_d Z ω ν δ X rows μ μ row F₀ U)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (hP : M.mem P X)
    (power : Source_d X μ P) (lim : M.IsLimitOrdinal μ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d f)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (hV : M.mem data.V X)
    (hY : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀ Y B₀ j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (hL : M.MemberSubset L k) (hSY : M.MemberSubset S Y)
    (hF : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j μ L S F)
    (derived : Ed_filter_d (kp_pair_l (ZF.modelsKP Z)) j μ μ U)
    (hcompX : ∀ A, M.mem A X → M.MemberSubset A μ →
      ∃ B, M.mem B X ∧ ∀ x, M.mem x B ↔ M.mem x μ ∧ ¬ M.mem x A) :
    ∃ b G p B S₁ Y₁ e,
      Js_order_zero_stage_d Z μ U X R b G p B S₁ ∧ Wc_iso_d B S₁ Y₁ e := by
  have normal : Js_phalanx_normal_measure_d X μ U := by
    obtain_dep ⟨_, _, _, _, _, h, _⟩ := selected
    exact h
  have hU := normal.2.1
  obtain_dep ⟨q, _, hq, seedSection⟩ :=
    js_order_zero_singleton_seed_section_exists_l Z owner data
  have seedImage :=
    js_order_zero_singleton_seed_image_actual_l Z owner hY emb crit hL hSY hF
      data hU derived hq seedSection
  exact js_collapsing_selected_order_zero_singleton_support_stage_seed_domain_l Z
    selected owner hP power lim source family coherent actual data hV
    owner.transitive hU hcompX hq seedSection (fun A _ hAU => seedImage A hAU)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
