import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSingletonSourcePushforward


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The singleton coordinate has a canonical source-owned section.  A row is
uniquely determined by its zero coordinate, so the seedSection and the supplied
projection are inverse on their actual domains. -/
theoremₛ js_order_zero_singleton_seed_section_exists_l
    {ω μ K X R L F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F) :
    ∃ q, M.mem q X ∧ Fn0_d μ data.D q ∧
      ∀ x, M.mem x μ → ∃ s, M.mem s data.D ∧
        Rd_entry_d x s q ∧ Rd_entry_d s x data.π := by
  obtain_dep ⟨_, sourceModel⟩ := owner.code
  have hD : M.mem data.D X := owner.space_mem_l Z data.one_mem data.space
  have hμ : M.mem μ X := owner.cardinal_mem
  have hzeroX : M.mem data.zero X :=
    owner.transitive data.one
      (owner.transitive ω owner.omega_mem data.one data.one_mem)
      data.zero data.zero_mem
  let ρ : Env M 2 :=
    ⟨Fin.cases data.zero (fun _ => data.D), fun _ => data.D⟩
  let φ : BinarySchema 2 := { code := closedₛ
    (.conj (.mem .newest (.bound 3))
      (rd_entry0_m (.bound 2) (.bound 1) .newest)) }
  have hd : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .conj (.mem ..) (rd_entry0_delta_l ..)
  have sat x s : φ.denote ρ x s ↔
      M.mem s data.D ∧ Rd_entry_d data.zero x s := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1]
    rfl
  have hρ : ∀ i, M.mem (ρ.bound i) X :=
    Fin.cases hzeroX (Fin.cases hD (fun i => Fin.elim0 i))
  have total x (hx : M.mem x μ) :
      ∃ s, M.mem s data.D ∧ φ.denote ρ x s := by
    obtainₛ s, hs, read := ⟪data.one ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hx
    have hsD : M.mem s data.D := (data.space s).mpr (fn0_of_function_l (ZF.modelsKP Z) hs)
    refine ⟨s, hsD, (sat x s).mpr ⟨hsD, ?_⟩⟩
    exact (read data.zero x).mpr ⟨data.zero_mem, rfl⟩
  obtain_dep ⟨q, hq, qfn, qread⟩ :=
    sc_uniform_source_l Z owner.omega owner.transitive sourceModel owner.theory
      φ hd ρ hρ hμ hD total
  refine ⟨q, hq, qfn, ?_⟩
  intro x hx
  obtain_dep ⟨s, hsD, hsx⟩ := qfn.2.1 x hx
  exact ⟨s, hsD, hsx, (data.projection_read s x).mpr
    ⟨hsD, ((sat x s).mp (qread x s hsx)).2⟩⟩

/-- Read back the source pushforward from the one actual seed-image membership
witness.  The witness is only required on the exact transitive seed domain
`Y`; membership in `U` brings the tested source subset into that domain.  No
independently selected measures are identified. -/
theoremₛ js_order_zero_singleton_source_pushforward_of_seed_image_l
    {X Y μ D π U V q : M.Domain}
    (hY : M.TransitiveSet Y)
    (hUY : M.mem U Y)
    (hcompX : ∀ A, M.mem A X → M.MemberSubset A μ →
      ∃ B, M.mem B X ∧ ∀ x, M.mem x B ↔ M.mem x μ ∧ ¬ M.mem x A)
    (hπ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π D μ) (hq : Fn0_d μ D q)
    (seedSection : ∀ x, M.mem x μ → ∃ s, M.mem s D ∧
      Rd_entry_d x s q ∧ Rd_entry_d s x π)
    (ultraU : Sf_ultra_d X μ U) (ultraV : Sf_ultra_d X D V)
    (seed_image : ∀ A, M.mem A Y → M.mem A U →
      ∃ C, M.mem C V ∧ ∀ s, M.mem s C ↔
        ∃ x, M.mem x A ∧ Rd_entry_d x s q) :
    Js_order_zero_singleton_source_pushforward_d X μ D π U V := by
  have hπFn : Fn0_d D μ π := fn0_of_function_l (ZF.modelsKP Z) hπ
  have hπfun := fn0_function_l (ZF.modelsKP Z) hπFn
  have hqfun := fn0_function_l (ZF.modelsKP Z) hq
  refine ⟨?_⟩
  intro A B hAX hBX hAμ hB
  constructor
  · intro hAU
    have hAY : M.mem A Y := hY U hUY A hAU
    obtain_dep ⟨C, hCV, hC⟩ := seed_image A hAY hAU
    have hCB : M.MemberSubset C B := by
      intro s hsC
      obtain_dep ⟨x, hxA, hxq⟩ := (hC s).mp hsC
      obtain_dep ⟨t, htD, hxqt, htπ⟩ := seedSection x (hAμ x hxA)
      have hst : s = t := hqfun.1.2 x s t hxq hxqt
      subst t
      exact (hB s).mpr ⟨htD, x, htπ, hxA⟩
    exact ultraV.upward C B hCV hBX (fun s hs => ((hB s).mp hs).1) hCB
  · intro hBV
    apply Classical.byContradiction
    intro hAU
    obtain_dep ⟨comp, complementMem, complementRead⟩ := hcompX A hAX hAμ
    have complementSubset : M.MemberSubset comp μ :=
      fun x hx => ((complementRead x).mp hx).1
    have complementLarge : M.mem comp U := by
      rcases ultraU.decides A comp hAX hAμ complementMem complementRead with same | other
      · exact (hAU same).elim
      · exact other
    obtain_dep ⟨C, hCV, hC⟩ := seed_image comp (hY U hUY comp complementLarge) complementLarge
    obtain_dep ⟨W, hW, hWB, hWC⟩ := ultraV.base.meet B C hBV hCV
    obtain_dep ⟨s, hsW⟩ := ultraV.proper W hW
    obtain_dep ⟨x, hxComp, hxq⟩ := (hC s).mp (hWC s hsW)
    obtain_dep ⟨t, htD, hxqt, htπ⟩ := seedSection x (complementSubset x hxComp)
    have hst : s = t := hqfun.1.2 x s t hxq hxqt
    subst t
    obtain_dep ⟨_, y, hsy, hyA⟩ := (hB s).mp (hWB s hsW)
    have hyx : y = x := hπfun.1.2 s y x hsy htπ
    exact ((complementRead x).mp hxComp).2 (hyx ▸ hyA)

/-- Actual consumer of the seed readback.  The selected order-zero ultrapower
and the singleton component are used together; the resulting source-owned
pushforward is consumed by the Round 91 selected-stage theorem. -/
theoremₛ js_collapsing_selected_order_zero_singleton_support_stage_seed_domain_l
    {ω ν δ X R rows row μ F₀ F U K P L c d f Y q : M.Domain}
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
    (hUY : M.mem U Y)
    (hcompX : ∀ A, M.mem A X → M.MemberSubset A μ →
      ∃ B, M.mem B X ∧ ∀ x, M.mem x B ↔ M.mem x μ ∧ ¬ M.mem x A)
    (hq : Fn0_d μ data.D q)
    (seedSection : ∀ x, M.mem x μ → ∃ s, M.mem s data.D ∧
      Rd_entry_d x s q ∧ Rd_entry_d s x data.π)
    (seed_image : ∀ A, M.mem A Y → M.mem A U →
      ∃ C, M.mem C data.V ∧ ∀ s, M.mem s C ↔
        ∃ x, M.mem x A ∧ Rd_entry_d x s q) :
    ∃ b G p B S Y₀ e,
      Js_order_zero_stage_d Z μ U X R b G p B S ∧ Wc_iso_d B S Y₀ e := by
  have normal : Js_phalanx_normal_measure_d X μ U := by
    obtain_dep ⟨_, _, _, _, _, h, _⟩ := selected
    exact h
  obtain_dep ⟨ultra, _, _, _, _⟩ :=
    js_collapsing_order_zero_ultrapower_map_l Z owner lim hP power normal
  have supportMeasure : Sf_ultra_d X data.D data.V :=
    family.at_l Z.1 data.measure data.support data.space
  have pushSource := js_order_zero_singleton_source_pushforward_of_seed_image_l Z
    hY hUY hcompX data.projection hq seedSection ultra supportMeasure seed_image
  exact js_collapsing_selected_order_zero_singleton_support_stage_source_pushforward_l
    Z selected owner hP power lim source family coherent actual data hV pushSource

/-- Construct the canonical seed section and feed the same actual readback
witness to the selected-stage consumer. -/
theoremₛ js_collapsing_selected_order_zero_singleton_support_stage_seed_readback_l
    {ω ν δ X R rows row μ F₀ F U K P L c d f Y : M.Domain}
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
    (hUY : M.mem U Y)
    (hcompX : ∀ A, M.mem A X → M.MemberSubset A μ →
      ∃ B, M.mem B X ∧ ∀ x, M.mem x B ↔ M.mem x μ ∧ ¬ M.mem x A)
    (seed_image : ∀ q : M.Domain, Fn0_d μ data.D q →
      (∀ x, M.mem x μ → ∃ s, M.mem s data.D ∧
        Rd_entry_d x s q ∧ Rd_entry_d s x data.π) →
      ∀ A, M.mem A Y → M.mem A U →
        ∃ C, M.mem C data.V ∧ ∀ s, M.mem s C ↔
          ∃ x, M.mem x A ∧ Rd_entry_d x s q) :
    ∃ b G p B S Y₀ e,
      Js_order_zero_stage_d Z μ U X R b G p B S ∧ Wc_iso_d B S Y₀ e := by
  obtain_dep ⟨q, _, hq, seedSection⟩ :=
    js_order_zero_singleton_seed_section_exists_l Z owner data
  exact js_collapsing_selected_order_zero_singleton_support_stage_seed_domain_l Z
    selected owner hP power lim source family coherent actual data hV
    hY hUY hcompX hq seedSection (seed_image q hq seedSection)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
