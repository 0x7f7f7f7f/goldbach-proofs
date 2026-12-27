import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.Model.SetTheory.Source.Transport

/-! # 根嵌入移动扩张子临界点时的实际代表

MSS 3.16 的提前根情形。施加模型的嵌入移动 κ，所属模型的复制则
保留扩张子的临界点 κ。先搬运实际函数，再在目标源中取定义域为
原有限 κ 幂的限制。内部有限列固定，故限制上的值仍逐项交换。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Js_early_root_rep_d / js_early_root_rep_m (π D Y f g) in M :=
  ⟪g ∈ Y ∧ ∃ F ∈ Y, ∃ B ∈ Y, ∃ E ∈ Y, rd_entry0_sat_l(f, F, π) ∧
    D ⊆ E ∧ Fn0_d(E, B, F) ∧ Res0_d(g, F, D, B)⟫

private theoremₛ js_cover_source_restriction_l {ω κ K Y S d D F B : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K Y S) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (dY : M.mem D Y) (fY : M.mem F Y) (bY : M.mem B Y) :
    ∃ g, M.mem g Y ∧ Res0_d g F D B := by
  let env : Env M 2 := ⟨Fin.cases B (fun _ => D), fun _ => D⟩
  let psi : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (Formula.existsMem (.bound 2) (kpair0_m (.bound 2) (.bound 1) .newest))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (kpair0_delta_l ..)) }
  have read p : psi.toUnarySchema.denote env p ↔
      ∃ s, M.mem s D ∧ ∃ y, M.mem y B ∧ KPair_d M p s y := by
    simp only [schema_eval, psi, Formula.satisfies_existsMem_iff, kpair0_sat_l Z.1] <;> rfl
  obtain_dep ⟨g, gY, accept⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega target.transitive
    my target.theory psi.toUnarySchema psi.delta0 env (Fin.cases bY (fun _ => dY)) fY
  have member p := (accept p).trans (and_congr_right fun _ => read p)
  exact ⟨g, gY, (fun p hp => ((member p).mp hp).1), (fun p hp => ((member p).mp hp).2),
    fun s hs y hy => ⟨fun ⟨p, pair, hp⟩ => ⟨p, pair, ((member p).mp hp).1⟩,
      fun ⟨p, pair, hp⟩ => ⟨p, pair, (member p).mpr ⟨hp, s, hs, y, hy, pair⟩⟩⟩⟩

/-- 任意内部有限长度的 κ 列逐点固定，允许图将 κ 本身送到更大的序数。 -/
theoremₛ js_cover_fixed_critical_tuple_l {ω κ κ' K K' X R Y S c d π n D s : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (κimage : Rd_entry_d κ κ' π) (low : ∀ x, M.mem x κ → Rd_entry_d x x π)
    (hn : M.mem n ω) (space : Ep_space_d κ n D) (hs : M.mem s D) : Rd_entry_d s s π := by
  have sX := source.transitive D (source.space_mem_l Z hn space) s hs
  obtain_dep ⟨t, _, st⟩ := map.1.1.2.2 s sX
  have nat := map.natural_l Z source.omega source.transitive target.transitive mx my source.omega_mem
  have fn := (space s).mp hs
  have image := (map.function_l Z source.omega source.transitive target.transitive mx my
    (nat n hn) κimage st).mp fn
  have eq := image.ext_l Z.1 fn (fun i hi => by
    obtain_dep ⟨x, hx, ix⟩ := fn.2.1 i hi
    exact ⟨x, (map.entry_l Z source.omega source.transitive target.transitive mx my
      (nat i (source.omega.transitive (ZF.modelsKP Z) n hn i hi)) (low x hx) st).mp ix, ix⟩)
  exact eq ▸ st

theoremₛ Js_early_root_rep_d.read_l {π D Y f g : M.Domain}
    (copy : Js_early_root_rep_d π D Y f g) (ty : M.TransitiveSet Y) :
    M.mem g Y ∧ Fn0_d D Y g ∧ ∃ F, Rd_entry_d f F π ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) g F D := by
  obtain_dep ⟨gY, F, _, B, bY, E, _, fF, sub, full, res⟩ := copy
  have cut := res0_restriction_l (ZF.modelsKP Z) full res
  have fn := cut.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP Z) full) sub
  exact ⟨gY, (fn0_of_function_l (ZF.modelsKP Z) fn).mono_target_l (ty B bY), F, fF, cut⟩

/-- 目标源内实际构造 π(f) 在原有限 κ 幂上的限制。 -/
theoremₛ js_cover_early_root_representative_l {ω κ κ' K K' X R Y S c d π n D f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (fX : M.mem f X) (fn : Fn0_d D X f) : ∃ g, Js_early_root_rep_d π D Y f g := by
  have dX := source.space_mem_l Z hn space
  obtain_dep ⟨E, eY, dE⟩ := map.1.1.2.2 D dX
  obtain_dep ⟨F, fY, fF⟩ := map.1.1.2.2 f fX
  have image := (Smap_d.sfun_l Z source.omega source.transitive target.transitive mx my map dE fF
    (source.function_l Z fX fn)).function_l target.transitive
  have sub : M.MemberSubset D E := fun s hs =>
    (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega mx my map
      (js_cover_fixed_critical_tuple_l Z source target mx my map crit.image crit.fixed hn space hs) dE).mp hs
  obtain_dep ⟨B, bY, envelope⟩ := (target.algebra_l (ZF.modelsKP Z)).envelope_l fY
  obtain_dep ⟨g, gY, res⟩ := js_cover_source_restriction_l Z target my
    (target.space_mem_l Z hn space) fY bY
  exact ⟨g, gY, F, fY, B, bY, E, eY, fF, sub, image.retarget_l (fun s y sy => (envelope s y sy).2), res⟩

theoremₛ Js_early_root_rep_d.value_l {ω κ κ' K K' X R Y S c d π n D f g : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ') (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (copy : Js_early_root_rep_d π D Y f g) :
    ∀ s x y, M.mem s D → Rd_entry_d x y π → (Rd_entry_d s x f ↔ Rd_entry_d s y g) := by
  obtain_dep ⟨_, _, F, fF, cut⟩ := copy.read_l Z target.transitive
  intro s x y hs xy
  have ss := js_cover_fixed_critical_tuple_l Z source target mx my map crit.image crit.fixed hn space hs
  exact (map.entry_l Z source.omega source.transitive target.transitive mx my ss xy fF).trans
    ((cut.2 s y).trans ⟨And.right, fun h => ⟨hs, h⟩⟩).symm

/-- 两个实际限制随原坐标拉回交换。原有限 κ 列的定义域保持同一。 -/
theoremₛ js_cover_early_root_pullback_l
    {ω κ κ' K K' X R Y S c d π m n D E r f g f' g' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (hm : M.mem m ω) (hn : M.mem n ω) (space : Ep_space_d κ m D) (space' : Ep_space_d κ n E)
    (fcopy : Js_early_root_rep_d π D Y f f') (gcopy : Js_early_root_rep_d π E Y g g')
    (pull : Ep_pull_d κ X m n r f g) : Ep_pull_d κ Y m n r f' g' := by
  have ff := (fcopy.read_l Z target.transitive).2.1
  have gg := (gcopy.read_l Z target.transitive).2.1
  have fv := fcopy.value_l Z source target mx my map crit hm space
  have gv := gcopy.value_l Z source target mx my map crit hn space'
  refine ⟨⟨D, space, ff⟩, ⟨E, space', gg⟩, fun s t hs ht y => ?_⟩
  have sE := (space' s).mpr hs
  have tD := (space t).mpr ht.1
  obtain_dep ⟨x, xX, sx⟩ := (pull.2.1.at_l Z.1 space').2.1 s sE
  obtain_dep ⟨y', yY, xy⟩ := map.1.1.2.2 x xX
  have left := (gv s x y' sE xy).mp sx
  have right := (fv t x y' tD xy).mp ((pull.2.2 s t hs ht x).mp sx)
  exact ⟨fun sy => gg.2.2 s sE y' yY y (gg.bound_l sy).2 left sy ▸ right,
    fun ty => ff.2.2 t tD y' yY y (ff.bound_l ty).2 right ty ▸ left⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
