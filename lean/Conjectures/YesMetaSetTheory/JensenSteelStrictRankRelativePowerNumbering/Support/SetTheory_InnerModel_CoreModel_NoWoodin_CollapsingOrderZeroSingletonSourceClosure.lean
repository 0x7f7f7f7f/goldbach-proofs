import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSingletonSupport

/-! # Source ownership of singleton representative precomposition

The coordinate domain is owned by the extender source.  Bounded separation then
constructs the coordinate projection and every representative precomposition
inside that same source.  Extensionality identifies the constructed projection
with the projection supplied by the actual singleton coordinate data.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_order_zero_singleton_source_separation_from_coordinates_l
    {ω μ K X R L F : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hμ : M.mem μ X)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F) :
    Js_order_zero_singleton_source_separation_d X μ data.D data.π := by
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
  refine ⟨?_⟩
  intro g h hg hgfn hh hcomp
  obtain_dep ⟨B, hB, boundB⟩ := js_source_value_envelope_l Z owner hg
  let ρh : Env M 3 :=
    ⟨Fin.cases π₀ (Fin.cases g (Fin.cases μ (fun _ => μ))), fun _ => μ⟩
  let φh : BinarySchema 3 := { code := closedₛ
    (Formula.existsMem (.bound 4)
      (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
        (rd_entry0_m .newest (.bound 1) (.bound 4)))) }
  have hdh : Formula.IsDelta0 φh.code.erase := by
    simp only [schema_read, φh]
    exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
  have satH s x : φh.denote ρh s x ↔
      ∃ y, M.mem y μ ∧ Rd_entry_d s y π₀ ∧ Rd_entry_d y x g := by
    simp only [φh, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]
    rfl
  have hρh : ∀ i, M.mem (ρh.bound i) X :=
    Fin.cases hπ₀ (Fin.cases hg (Fin.cases hμ (fun i => Fin.elim0 i)))
  have totalH s (hs : M.mem s data.D) :
      ∃ x, M.mem x B ∧ φh.denote ρh s x := by
    obtain_dep ⟨y, hy, hsy⟩ := π₀fn.2.1 s hs
    obtain_dep ⟨x, _, hyx⟩ := hgfn.2.1 y hy
    exact ⟨x, boundB y x hyx, (satH s x).mpr ⟨y, hy, hsy, hyx⟩⟩
  obtain_dep ⟨h₀, hh₀, h₀fn, h₀read⟩ :=
    sc_uniform_source_l Z owner.omega owner.transitive sourceModel owner.theory
      φh hdh ρh hρh hD hB totalH
  have h₀fnX : Fn0_d data.D X h₀ :=
    h₀fn.mono_target_l (owner.transitive B hB)
  have hcomp₀ : ∀ s x, Rd_entry_d s x h₀ ↔
      ∃ y, Rd_entry_d s y π₀ ∧ Rd_entry_d y x g := by
    intro s x
    constructor
    · intro hsx
      obtain_dep ⟨y, _, sy, yx⟩ := (satH s x).mp (h₀read s x hsx)
      exact ⟨y, sy, yx⟩
    · rintro ⟨y, hsy, hyx⟩
      have hsD := (π₀fn.bound_l hsy).1
      obtain_dep ⟨z, _, hsz⟩ := h₀fnX.2.1 s hsD
      obtain_dep ⟨y', _, hsy', hy'z⟩ :=
        (satH s z).mp (h₀read s z hsz)
      have hy'y : y' = y :=
        (fn0_function_l (ZF.modelsKP Z) π₀fn).1.2 s y' y hsy' hsy
      have hyz : Rd_entry_d y z g := hy'y ▸ hy'z
      have hzx : z = x := (fn0_function_l (ZF.modelsKP Z) hgfn).1.2 y z x hyz hyx
      exact hzx ▸ hsz
  have hcomp₀' : ∀ s x, Rd_entry_d s x h₀ ↔
      ∃ y, Rd_entry_d s y data.π ∧ Rd_entry_d y x g := by
    simpa only [hπeq] using hcomp₀
  have heq : h = h₀ :=
    js_order_zero_singleton_precompose_unique_l Z data.projection hgfn hh h₀fnX
      hcomp hcomp₀'
  rw [heq]
  exact hh₀

/-- The source-owned singleton separation feeds the existing selected-stage
consumer without adding representative-composition closure or atomic transport
as hypotheses. -/
theoremₛ js_collapsing_selected_order_zero_singleton_support_stage_source_owned_l
    {ω ν δ X R rows row μ F₀ F U K P L c d f : M.Domain}
    (selected : Js_collapsing_selected_order_zero_row_d Z ω ν δ X rows μ μ row F₀ U)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (hP : M.mem P X)
    (power : Source_d X μ P) (lim : M.IsLimitOrdinal μ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d f)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (push : Js_order_zero_singleton_pushforward_d μ data.D data.π U data.V) :
    ∃ b G p B S Y e,
      Js_order_zero_stage_d Z μ U X R b G p B S ∧ Wc_iso_d B S Y e := by
  have normal : Js_phalanx_normal_measure_d X μ U := by
    obtain_dep ⟨_, _, _, _, _, h, _⟩ := selected
    exact h
  have separate :=
    js_order_zero_singleton_source_separation_from_coordinates_l Z owner normal.1 data
  exact js_collapsing_selected_order_zero_singleton_support_stage_l Z selected owner hP
    power lim source family coherent actual data push separate

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
