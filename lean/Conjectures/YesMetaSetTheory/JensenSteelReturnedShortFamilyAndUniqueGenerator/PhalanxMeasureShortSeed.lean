import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortFamilyAndUniqueGenerator.PhalanxMeasureShortCoordinateAtoms

/-! # 短支撑的种子在原坍塌中的读回

坐标投影沿原测度坐标复合。低于 κ 的坐标成为常值，κ 成为恒等函数。
同一个有限坐标代表在原极限的坍塌中取值为该坐标。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原坐标代表沿原测度投影的复合，是实际源中的常值图或恒等图。 -/
theoremₛ js_measure_coordinate_pullback_l {ω κ K X R L n a D i α f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (hn : M.mem n ω) (support : Fn0_d n L a) (edge : Rd_entry_d i α a)
    (space : Ep_space_d κ n D) (hfX : M.mem f X) (coord : Ep_coord_d κ D i f) :
    ∃ g h, M.mem g X ∧ M.mem h X ∧ Fn0_d κ D g ∧
      (∀ x s, Rd_entry_d x s g ↔ M.mem x κ ∧ Fn0_d n κ s ∧ Js_measure_patch_d κ L n a x s) ∧
      Cp0_d κ D κ g f h ∧
      ∀ x y, Rd_entry_d x y h ↔ M.mem x κ ∧ ((α = κ ∧ y = x) ∨ (M.mem α κ ∧ y = α)) := by
  obtain_dep ⟨c, model⟩ := source.code
  have hκ := source.cardinal_mem
  have hDX := source.space_mem_l Z hn space
  have haX := sc_finite_function_l (ZF.modelsKP Z) source.omega source.transitive (source.algebra_l (ZF.modelsKP Z)).pair
    (source.algebra_l (ZF.modelsKP Z)).union source.omega_mem (source.transitive L hL) hn support
  obtain_dep ⟨g, hg, project, graph⟩ := js_measure_short_coordinates_l Z source hκ hL succ hn haX support hDX space
  obtain_dep ⟨h, hh, broad⟩ := sc_compose_l Z source.omega source.transitive model source.theory
    hκ hDX hg hfX project (coord.1.mono_target_l (source.transitive κ hκ))
  have comp := broad.retarget_l coord.1
  refine ⟨g, h, hg, hh.1, project, graph, comp, fun x y => ⟨?_, ?_⟩⟩
  · intro xy
    obtain_dep ⟨s, xs, sy⟩ := (comp.entry_l project coord.1).mp xy
    obtain ⟨hx, fn, patch⟩ := (graph x s).mp xs
    have iy := ((coord.2 s y).mp sy).2
    have sf := fn0_function_l (ZF.modelsKP Z) fn
    refine ⟨hx, ?_⟩
    rcases (succ α).mp (support.bound_l edge).2 with low | same
    · have ia := js_measure_patch_low_value_l Z support edge low patch
      exact Or.inr ⟨low, sf.1.2 i y α iy ia⟩
    · have eq := Z.1.eq_of_same_members α κ same
      have ix := js_measure_patch_top_value_l Z support (eq ▸ edge) patch
      exact Or.inl ⟨eq, sf.1.2 i y x iy ix⟩
  · rintro ⟨hx, value⟩
    obtain_dep ⟨s, hs, xs⟩ := project.2.1 x hx
    have patch := ((graph x s).mp xs).2.2
    refine (comp.entry_l project coord.1).mpr ⟨s, xs, (coord.2 s y).mpr ⟨hs, ?_⟩⟩
    rcases value with ⟨eq, rfl⟩ | ⟨low, rfl⟩
    · exact js_measure_patch_top_value_l Z support (eq ▸ edge) patch
    · exact js_measure_patch_low_value_l Z support edge low patch

/-- 给出原商中的坐标代表、其实际坍塌值和该代表在原测度上的复合图。 -/
theoremₛ js_measure_short_seed_read_l {ω κ K X R L F J O A B p T V q C W Y e α : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (ord : M.IsOrdinal κ)
    (hL : M.mem L X) (succ : M.SuccessorOf L κ) (hα : M.mem α L)
    (family : Em_source_d ω κ L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F)
    (atoms : Ea_atoms_d ω κ L F) (normal : En_source_d ω κ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O A B p T V) (limit : Di_limit_d B p T V q C W)
    (collapse : Wc_graph_d C W e) (he : Fn0_d C Y e) :
    ∃ H n a i D f g h, M.mem H C ∧ Fn0_d n L a ∧ Rd_entry_d i α a ∧ Ep_space_d κ n D ∧
      Ep_coord_d κ D i f ∧ Ep_repr_d q a f H ∧ Rd_entry_d H α e ∧ M.mem g X ∧ M.mem h X ∧
      Fn0_d κ D g ∧
      (∀ x s, Rd_entry_d x s g ↔ M.mem x κ ∧ Fn0_d n κ s ∧ Js_measure_patch_d κ L n a x s) ∧
      Cp0_d κ D κ g f h ∧
      ∀ x y, Rd_entry_d x y h ↔ M.mem x κ ∧ ((α = κ ∧ y = x) ∨ (M.mem α κ ∧ y = α)) := by
  have ordL := KP.successor_isOrdinal (ZF.modelsKP Z) ord succ
  obtain_dep ⟨H, hHC, seed⟩ := ep_seed_exists_l Z source family system limit hα
  have value := (ep_seed_collapse_l Z source ord.transitive ordL.transitive family coherent atoms
    normal system limit collapse he).2 α H seed
  obtain_dep ⟨n, a, i, D, f, support, edge, space, coord, repr⟩ := seed
  obtain_dep ⟨hfX, m, hn, support', _, _, _⟩ := repr.source_l Z family system limit
  have eq := support'.domain_eq_l Z.1 support
  subst m
  obtain_dep ⟨g, h, hg, hh, project, read, comp, law⟩ := js_measure_coordinate_pullback_l Z source
    hL succ hn support edge space hfX coord
  exact ⟨H, n, a, i, D, f, g, h, hHC, support, edge, space, coord, repr, value, hg, hh, project, read, comp, law⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
