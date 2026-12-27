import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureShortFamily
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SeedCollapse
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceComposition

/-! # 同一短测度的代表复合

把有限支撑中每个 κ 坐标统一换成同一个测度变量。实际复合在源内形成，
沿扩张子系统的每条坐标重排严格相容。单坐标读取给出复合的右逆。
-/
namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Js_measure_short_projection_d / js_measure_short_projection_m (X κ L n a D t) in M :=
  ⟪t ∈ X ∧ Fn0_d(κ, D, t) ∧ ∀ x ∈ κ, ∀ s ∈ D,
    rd_entry0_sat_l(x, s, t) → Js_measure_patch_d(κ, L, n, a, x, s)⟫

set_predicate Js_measure_short_value_d / js_measure_short_value_m (ω X κ L a f g) in M :=
  ⟪g ∈ X ∧ ∃ n ∈ ω, ∃ D t, Fn0_d(n, L, a) ∧ Ep_space_d(κ, n, D) ∧
    Js_measure_short_projection_d(X, κ, L, n, a, D, t) ∧ Cp0_d(κ, D, X, t, f, g)⟫

include Z in
/-- 读取实际投影图的每一条边。 -/
theoremₛ js_measure_short_projection_read_l {X κ L n a D t x s : M.Domain}
    (ha : Fn0_d n L a) (space : Ep_space_d κ n D)
    (ht : Js_measure_short_projection_d X κ L n a D t) :
    Rd_entry_d x s t ↔ M.mem x κ ∧ Fn0_d n κ s ∧ Js_measure_patch_d κ L n a x s := by
  refine ⟨fun edge => ?_, fun ⟨hx, fs, patch⟩ => ?_⟩
  · have h := ht.2.1.bound_l edge
    exact ⟨h.1, (space s).mp h.2, ht.2.2 x h.1 s h.2 edge⟩
  · obtain_dep ⟨r, hr, edge⟩ := ht.2.1.2.1 x hx
    have eq := js_measure_patch_unique_l Z ha ((space r).mp hr) fs
      (ht.2.2 x hx r hr edge) patch
    exact eq ▸ edge

include Z in
theoremₛ js_measure_short_projection_unique_l {X κ L n a D t t' : M.Domain}
    (ha : Fn0_d n L a) (space : Ep_space_d κ n D)
    (ht : Js_measure_short_projection_d X κ L n a D t)
    (ht' : Js_measure_short_projection_d X κ L n a D t') : t = t' := by
  apply ht.2.1.ext_l Z.1 ht'.2.1
  intro x hx
  obtain_dep ⟨s, _, edge⟩ := ht.2.1.2.1 x hx
  exact ⟨s, edge, (js_measure_short_projection_read_l Z ha space ht').mpr
    ((js_measure_short_projection_read_l Z ha space ht).mp edge)⟩

theoremₛ js_measure_short_projection_l {ω κ K X R L n a D : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (hn : M.mem n ω) (ha : Fn0_d n L a) (space : Ep_space_d κ n D) :
    ∃ t, Js_measure_short_projection_d X κ L n a D t := by
  obtain_dep ⟨S, hS, supports⟩ := (source.sequences_l (ZF.modelsKP Z)).1 L hL
  have haX := source.transitive S hS a ((supports a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ha⟩)
  obtain_dep ⟨t, ht, fn, read⟩ := js_measure_short_coordinates_l Z source source.cardinal_mem
    hL succ hn haX ha (source.space_mem_l Z hn space) space
  exact ⟨t, ht, fn, fun x _ s _ edge => ((read x s).mp edge).2.2⟩

/-- 在源内形成 f 与短支撑投影的实际复合。 -/
theoremₛ js_measure_short_value_exists_l {ω κ K X R L n a D f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (hn : M.mem n ω) (ha : Fn0_d n L a) (space : Ep_space_d κ n D)
    (hfX : M.mem f X) (hf : Fn0_d D X f) :
    ∃ g, Js_measure_short_value_d ω X κ L a f g := by
  obtain_dep ⟨t, ht⟩ := js_measure_short_projection_l Z source hL succ hn ha space
  obtain_dep ⟨c, model⟩ := source.code
  obtain_dep ⟨g, hg, comp⟩ := sc_compose_l Z source.omega source.transitive model source.theory
    source.cardinal_mem (source.space_mem_l Z hn space) ht.1 hfX ht.2.1 hf
  exact ⟨g, hg.1, n, hn, D, t, ha, space, ht, comp⟩

include Z in
/-- 原过渡箭头的代表重排，在同一测度变量上给出严格相同的复合图。 -/
theoremₛ js_measure_short_value_reindex_l {ω X κ L m n a b r f g f' g' : M.Domain}
    (hr : Fn0_d m n r) (hb : Fn0_d n L b) (ha : Cp0_d m n L r b a)
    (pull : Ep_pull_d κ X m n r f g)
    (left : Js_measure_short_value_d ω X κ L a f f')
    (right : Js_measure_short_value_d ω X κ L b g g') : f' = g' := by
  obtain_dep ⟨_, m', _, D, t, ha', hD, ht, hft⟩ := left
  obtain_dep ⟨_, n', _, E, v, hb', hE, hv, hgv⟩ := right
  have em := ha'.domain_eq_l Z.1 ha.1
  have en := hb'.domain_eq_l Z.1 hb
  subst m' n'
  have ff := pull.1.at_l Z.1 hD
  have fg := pull.2.1.at_l Z.1 hE
  apply hft.1.ext_l Z.1 hgv.1
  intro x hx
  obtain_dep ⟨s, hs, xs⟩ := hv.2.1.2.1 x hx
  obtain_dep ⟨p, hp, xp⟩ := ht.2.1.2.1 x hx
  have fs := (hE s).mp hs
  obtain_dep ⟨w, hsw⟩ := cp0_exists_l (ZF.modelsKP Z) hr fs
  have patch : Js_measure_patch_d κ L m a x w := by
    intro i hi y hy iy
    obtain_dep ⟨j, hj, ij⟩ := hr.2.1 i hi
    have jy := (ha.value_l hr hb ij).mp iy
    rcases hv.2.2 x hx s hs xs j hj y hy jy with hit | low
    · exact Or.inl ⟨hit.1, (hsw.value_l hr fs ij).mpr hit.2⟩
    · exact Or.inr ⟨low.1, (hsw.value_l hr fs ij).mpr low.2⟩
  have eq := js_measure_patch_unique_l Z ha.1 hsw.1 ((hD p).mp hp) patch (ht.2.2 x hx p hp xp)
  obtain_dep ⟨y, _, xy⟩ := hft.1.2.1 x hx
  have hpy := (hft.value_l ht.2.1 ff xp).mp xy
  have hsy := (pull.2.2 s p fs (eq ▸ hsw) y).mpr hpy
  exact ⟨y, xy, (hgv.value_l hv.2.1 fg xs).mpr hsy⟩

/-- 任意普通测度代表都在只含 κ 的实际单坐标支撑中读回，支撑图本身逐点读成 κ。 -/
theoremₛ js_measure_short_singleton_read_l {ω κ K X R L g : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (hgX : M.mem g X) (hg : Fn0_d κ X g) :
    ∃ n a D f, M.mem n ω ∧ Ei_d ω L a ∧ Fn0_d n L a ∧ Ep_space_d κ n D ∧
      M.mem f X ∧ Fn0_d D X f ∧ Js_measure_short_value_d ω X κ L a f g ∧
      (∀ i y, Rd_entry_d i y a → y = κ) := by
  obtain_dep ⟨n, ⟨z, hz, hzn⟩, hn⟩ := source.omega.exists_ordinalOne_mem
  have hκL := succ.predecessor_mem
  obtain_dep ⟨a, ha, read⟩ := fn0_constant_l (ZF.modelsKP Z) (A := n) hκL
  have single i (hi : M.mem i n) : i = z := ((hzn i).mp hi).elim
    (fun h => (hz i h).elim) (Z.1.eq_of_same_members i z)
  have haI : Ei_d ω L a := ⟨n, hn, ha, fun i j _ hi hj =>
    (single i (ha.bound_l hi).1).trans (single j (ha.bound_l hj).1).symm⟩
  obtain_dep ⟨D, hDX, space⟩ := source.space_l Z hn
  obtain_dep ⟨e, heX, he⟩ := source.coordinate_l Z hn space hzn.predecessor_mem
  obtain_dep ⟨t, ht⟩ := js_measure_short_projection_l Z source hL succ hn ha space
  obtain_dep ⟨c, model⟩ := source.code
  obtain_dep ⟨f, hf, comp⟩ := sc_compose_l Z source.omega source.transitive model source.theory
    hDX source.cardinal_mem heX hgX he.1 hg
  have back : Cp0_d κ D X t f g := by
    refine ⟨hg, fun x hx => ?_⟩
    obtain_dep ⟨s, hs, xs⟩ := ht.2.1.2.1 x hx
    obtain_dep ⟨y, hy, xy⟩ := hg.2.1 x hx
    have atκ := (read z κ).mpr ⟨hzn.predecessor_mem, rfl⟩
    have k := ht.2.2 x hx s hs xs z hzn.predecessor_mem κ hκL atκ
    have zx : Rd_entry_d z x s := k.elim And.right
      (fun low => (KP.mem_irrefl_d (ZF.modelsKP Z) κ low.1).elim)
    have sx := (he.2 s x).mpr ⟨hs, zx⟩
    exact ⟨s, hs, y, hy, xs, (comp.value_l he.1 hg sx).mpr xy, xy⟩
  have value : Js_measure_short_value_d ω X κ L a f g :=
    ⟨hgX, n, hn, D, t, ha, space, ht, back⟩
  exact ⟨n, a, D, f, hn, haI, ha, space, hf.1, comp.1, value, fun i y iy => ((read i y).mp iy).2⟩

/-- 任意普通测度代表都在只含 κ 的实际单坐标支撑中读回。 -/
theoremₛ js_measure_short_singleton_l {ω κ K X R L g : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (hgX : M.mem g X) (hg : Fn0_d κ X g) :
    ∃ n a D f, M.mem n ω ∧ Ei_d ω L a ∧ Fn0_d n L a ∧ Ep_space_d κ n D ∧
      M.mem f X ∧ Fn0_d D X f ∧ Js_measure_short_value_d ω X κ L a f g := by
  obtain_dep ⟨n, a, D, f, hn, haI, ha, space, hfX, hf, value, _⟩ :=
    js_measure_short_singleton_read_l Z source hL succ hgX hg
  exact ⟨n, a, D, f, hn, haI, ha, space, hfX, hf, value⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
