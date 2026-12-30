import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSingletonSourceClosure
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingStabilizationUltrapowerStep


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_order_zero_singleton_projection_source_owned_l
    {ω μ K X R L F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F) :
    M.mem data.π X := by
  obtain_dep ⟨_, sourceModel⟩ := owner.code
  have hD : M.mem data.D X := owner.space_mem_l Z data.one_mem data.space
  have hzeroX : M.mem data.zero X :=
    owner.transitive data.one
      (owner.transitive ω owner.omega_mem data.one data.one_mem)
      data.zero data.zero_mem
  let ρπ : Env M 1 := ⟨fun _ => data.zero, fun _ => data.D⟩
  let φπ : BinarySchema 1 := {
    code := closedₛ (rd_entry0_m (.bound 2) .newest (.bound 1)) }
  have hdπ : Formula.IsDelta0 φπ.code.erase := by
    simp only [schema_read, φπ]
    exact rd_entry0_delta_l ..
  have satπ s x : φπ.denote ρπ s x ↔ Rd_entry_d data.zero x s := by
    simp only [φπ, schema_eval, rd_entry0_sat_l Z.1]
    rfl
  have hρπ : ∀ i, M.mem (ρπ.bound i) X :=
    Fin.cases hzeroX (fun i => Fin.elim0 i)
  have hμ : M.mem μ X := owner.cardinal_mem
  have totalπ s (hs : M.mem s data.D) :
      ∃ x, M.mem x μ ∧ φπ.denote ρπ s x := by
    have row := (data.space s).mp hs
    obtain_dep ⟨x, hx, hzx⟩ := row.2.1 data.zero data.zero_mem
    exact ⟨x, hx, (satπ s x).mpr hzx⟩
  obtain_dep ⟨π₀, hπ₀, π₀fn, π₀read⟩ :=
    sc_uniform_source_l Z owner.omega owner.transitive sourceModel owner.theory
      φπ hdπ ρπ hρπ hD hμ totalπ
  have hπeq : π₀ = data.π := by
    apply π₀fn.ext_l Z.1 (fn0_of_function_l (ZF.modelsKP Z) data.projection)
    intro s hs
    obtain_dep ⟨x, _, hsx⟩ := π₀fn.2.1 s hs
    refine ⟨x, hsx, ?_⟩
    exact (data.projection_read s x).mpr
      ⟨hs, (satπ s x).mp (π₀read s x hsx)⟩
  exact hπeq ▸ hπ₀

include Z in
theoremₛ js_order_zero_singleton_preimage_source_owned_l
    {ω μ K X R L F A : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (hA : M.mem A X) :
    ∃ B, M.mem B X ∧ ∀ s, M.mem s B ↔ M.mem s data.D ∧
      ∃ x, Rd_entry_d s x data.π ∧ M.mem x A := by
  obtain_dep ⟨_, sourceModel⟩ := owner.code
  have hD : M.mem data.D X := owner.space_mem_l Z data.one_mem data.space
  have hπ : M.mem data.π X :=
    js_order_zero_singleton_projection_source_owned_l Z owner data
  let ρ : Env M 2 := ⟨Fin.cases data.π (fun _ => A), fun _ => data.D⟩
  let φ : UnarySchema 2 := { code := closedₛ
    (Formula.existsMem (.bound 2)
      (rd_entry0_m (.bound 1) .newest (.bound 2))) }
  have hd : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .existsMem _ (rd_entry0_delta_l ..)
  have sat s : φ.denote ρ s ↔ ∃ x, Rd_entry_d s x data.π ∧ M.mem x A := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    exact exists_congr fun _ => and_comm
  have hρ : ∀ i, M.mem (ρ.bound i) X :=
    Fin.cases hπ (fun _ => hA)
  obtain_dep ⟨B, hB, read⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive sourceModel owner.theory
      φ hd ρ hρ hD
  exact ⟨B, hB, fun s => (read s).trans (and_congr_right fun _ => sat s)⟩

include Z in
theoremₛ js_order_zero_singleton_image_source_owned_l
    {ω μ K X R L F B : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (hB : M.mem B X) :
    ∃ A, M.mem A X ∧ ∀ x, M.mem x A ↔ M.mem x μ ∧
      ∃ s, M.mem s B ∧ Rd_entry_d s x data.π := by
  obtain_dep ⟨_, sourceModel⟩ := owner.code
  have hπ : M.mem data.π X :=
    js_order_zero_singleton_projection_source_owned_l Z owner data
  have hμ : M.mem μ X := owner.cardinal_mem
  let ρ : Env M 2 := ⟨Fin.cases data.π (fun _ => B), fun _ => μ⟩
  let φ : UnarySchema 2 := { code := closedₛ
    (Formula.existsMem (.bound 2)
      (rd_entry0_m .newest (.bound 1) (.bound 2))) }
  have hd : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .existsMem _ (rd_entry0_delta_l ..)
  have sat x : φ.denote ρ x ↔ ∃ s, M.mem s B ∧ Rd_entry_d s x data.π := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  have hρ : ∀ i, M.mem (ρ.bound i) X :=
    Fin.cases hπ (fun _ => hB)
  obtain_dep ⟨A, hA, read⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive sourceModel owner.theory
      φ hd ρ hρ hμ
  exact ⟨A, hA, fun x => (read x).trans (and_congr_right fun _ => sat x)⟩

structure Js_order_zero_singleton_source_pushforward_d
    (X μ D π U V : M.Domain) : Prop where
  read : ∀ A B, M.mem A X → M.mem B X → M.MemberSubset A μ →
    (∀ s, M.mem s B ↔ M.mem s D ∧
      ∃ x, Rd_entry_d s x π ∧ M.mem x A) →
    (M.mem A U ↔ M.mem B V)

theoremₛ js_order_zero_singleton_pushforward_ambient_lift_l
    {ω μ K X R L F U : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (hX : M.TransitiveSet X) (hU : M.mem U X) (hV : M.mem data.V X)
    (push : Js_order_zero_singleton_source_pushforward_d X μ data.D data.π U data.V) :
    Js_order_zero_singleton_pushforward_d μ data.D data.π U data.V := by
  have hπFn : Fn0_d data.D μ data.π := fn0_of_function_l (ZF.modelsKP Z) data.projection
  refine ⟨?_⟩
  intro A B hAμ hB
  constructor
  · intro hAU
    have hAX : M.mem A X := hX U hU A hAU
    obtain_dep ⟨B₀, hB₀X, readB₀⟩ :=
      js_order_zero_singleton_preimage_source_owned_l Z owner data hAX
    have hB₀V : M.mem B₀ data.V :=
      (push.read A B₀ hAX hB₀X hAμ readB₀).mp hAU
    have same : B₀ = B := Z.1.eq_of_same_members B₀ B
      (fun s => (readB₀ s).trans (hB s).symm)
    exact same ▸ hB₀V
  · intro hBV
    have hBX : M.mem B X := hX data.V hV B hBV
    obtain_dep ⟨A₀, hA₀X, readA₀⟩ :=
      js_order_zero_singleton_image_source_owned_l Z owner data hBX
    have hA₀μ : M.MemberSubset A₀ μ := fun x hx => ((readA₀ x).mp hx).1
    have hBA : ∀ s, M.mem s B ↔ M.mem s data.D ∧
        ∃ x, Rd_entry_d s x data.π ∧ M.mem x A₀ := by
      intro s
      constructor
      · intro hsB
        obtain_dep ⟨hsD, x, hsx, hxA⟩ := (hB s).mp hsB
        exact ⟨hsD, x, hsx, (readA₀ x).mpr ⟨hAμ x hxA, s, hsB, hsx⟩⟩
      · rintro ⟨hsD, x, hsx, hxA₀⟩
        obtain_dep ⟨hxμ, t, htB, htx⟩ := (readA₀ x).mp hxA₀
        have same : s = t := data.projection_injective s t x hsx htx
        exact same.symm ▸ htB
    have hA₀U : M.mem A₀ U :=
      (push.read A₀ B hA₀X hBX hA₀μ hBA).mpr hBV
    have same : A₀ = A := by
      apply Z.1.eq_of_same_members
      intro x
      constructor
      · intro hxA₀
        obtain_dep ⟨hxμ, s, hsB, hsx⟩ := (readA₀ x).mp hxA₀
        obtain_dep ⟨_, y, hsy, hyA⟩ := (hB s).mp hsB
        have same : y = x :=
          (fn0_function_l (ZF.modelsKP Z) hπFn).1.2 s y x hsy hsx
        exact same ▸ hyA
      · intro hxA
        have hxμ := hAμ x hxA
        obtainₛ s, hs, hsread := ⟪data.one ↦ x⟫ using (kp_pair_l (ZF.modelsKP Z)) via hxμ
        have hsD : M.mem s data.D :=
          (data.space s).mpr (fn0_of_function_l (ZF.modelsKP Z) hs)
        have hsx : Rd_entry_d s x data.π :=
          (data.projection_read s x).mpr
            ⟨hsD, (hsread data.zero x).mpr ⟨data.zero_mem, rfl⟩⟩
        exact (readA₀ x).mpr ⟨hxμ, s, (hB s).mpr ⟨hsD, x, hsx, hxA⟩, hsx⟩
    exact same ▸ hA₀U

theoremₛ js_collapsing_selected_order_zero_singleton_support_stage_source_pushforward_l
    {ω ν δ X R rows row μ F₀ F U K P L c d f : M.Domain}
    (selected : Js_collapsing_selected_order_zero_row_d Z ω ν δ X rows μ μ row F₀ U)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (hP : M.mem P X)
    (power : Source_d X μ P) (lim : M.IsLimitOrdinal μ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d f)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (hV : M.mem data.V X)
    (push : Js_order_zero_singleton_source_pushforward_d X μ data.D data.π U data.V) :
    ∃ b G p B S Y e,
      Js_order_zero_stage_d Z μ U X R b G p B S ∧ Wc_iso_d B S Y e := by
  have normal : Js_phalanx_normal_measure_d X μ U := by
    obtain_dep ⟨_, _, _, _, _, normal, _⟩ := selected
    exact normal
  have hU := normal.2.1
  have fullPush := js_order_zero_singleton_pushforward_ambient_lift_l Z owner data
    owner.transitive hU hV push
  exact js_collapsing_selected_order_zero_singleton_support_stage_source_owned_l Z selected
    owner hP power lim source family coherent actual data fullPush

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
