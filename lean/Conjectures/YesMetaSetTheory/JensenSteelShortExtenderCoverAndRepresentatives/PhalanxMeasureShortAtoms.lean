import Conjectures.YesMetaSetTheory.JensenSteelShortExtenderCoverAndRepresentatives.PhalanxMeasureShortPullback
import YesMetaZFC.Model.SetTheory.ReducedPower.Restriction

/-! # 同一短测度的原子判定

每项原子试验先在源中形成精确真值集。实际坐标投影取其逆像，有限
分量的测度一判定由此精确等价于原正规测度 U 的测度一判定。
-/
namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_measure_short_large_l {ω κ K X R L n a D U V t A : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (ha : Fn0_d n L a) (space : Ep_space_d κ n D)
    (ht : Js_measure_short_projection_d X κ L n a D t)
    (component : Js_measure_component_d X κ L n a U D V)
    (ultraU : Sf_ultra_d X κ U) (ultraV : Sf_ultra_d X D V)
    {ψ θ : M.Domain → Prop} (hA : M.mem A X)
    (test : ∀ s, M.mem s A ↔ M.mem s D ∧ ψ s)
    (point : ∀ x s, Rd_entry_d x s t → (ψ s ↔ θ x)) :
    (∃ B, M.mem B V ∧ ∀ s, M.mem s B → ψ s) ↔
      ∃ C, M.mem C U ∧ ∀ x, M.mem x C → θ x := by
  obtain_dep ⟨c, model⟩ := source.code
  obtain_dep ⟨B, hB, pull⟩ := sc_pull_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive model source.theory
    source.cardinal_mem ht.1 hA
  have read x s := js_measure_short_projection_read_l Z (x := x) (s := s) ha space ht
  have pre x : M.mem x B ↔ M.mem x κ ∧ Js_measure_test_d κ L n a A x := by
    refine (pull x).trans (and_congr_right fun hx => ?_)
    refine exists_congr fun s => and_congr_right fun _ => ?_
    exact (read x s).trans (and_iff_right hx)
  have measured : M.mem A V ↔ M.mem B U := by
    refine ⟨?_, fun h => (component A).mpr ⟨hA, fun s hs => ((test s).mp hs).1,
      B, h, fun x hx => ((pre x).mp hx).1, fun x hx => (pre x).trans (and_iff_right hx)⟩⟩
    intro h
    obtain_dep ⟨_, _, C, hCU, hC⟩ := (component A).mp h
    have eq := Z.1.eq_of_same_members C B fun x =>
      ⟨fun hx => (pre x).mpr ⟨hC.1 x hx, (hC.2 x (hC.1 x hx)).mp hx⟩,
        fun hx => (hC.2 x ((pre x).mp hx).1).mpr ((pre x).mp hx).2⟩
    exact eq ▸ hCU
  have pulled x : M.mem x B ↔ M.mem x κ ∧ θ x := by
    refine (pull x).trans ⟨?_, ?_⟩
    · rintro ⟨hx, s, hs, edge⟩
      exact ⟨hx, (point x s edge).mp ((test s).mp hs).2⟩
    · rintro ⟨hx, value⟩
      obtain_dep ⟨s, hs, edge⟩ := ht.2.1.2.1 x hx
      exact ⟨hx, s, (test s).mpr ⟨hs, (point x s edge).mpr value⟩, edge⟩
  have large {E W C : M.Domain} {P : M.Domain → Prop} (ultra : Sf_ultra_d X E W)
      (hC : M.mem C X) (spec : ∀ x, M.mem x C ↔ M.mem x E ∧ P x) :
      (∃ H, M.mem H W ∧ ∀ x, M.mem x H → P x) ↔ M.mem C W := by
    refine ⟨fun ⟨H, hH, hit⟩ => ultra.upward H C hH hC (fun x hx => ((spec x).mp hx).1)
      (fun x hx => (spec x).mpr ⟨ultra.base.bounds H hH x hx, hit x hx⟩),
      fun h => ⟨C, h, fun x hx => ((spec x).mp hx).2⟩⟩
  exact (large ultraV hA test).trans (measured.trans (large ultraU hB pulled).symm)

/-- 同一短分量的两个代表复合到 κ 后，等号与隶属均保持并反映。 -/
theoremₛ js_measure_short_value_atoms_l {ω κ K X R L n a D U V f g f' g' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (hn : M.mem n ω)
    (ha : Fn0_d n L a) (space : Ep_space_d κ n D)
    (component : Js_measure_component_d X κ L n a U D V)
    (ultraU : Sf_ultra_d X κ U) (ultraV : Sf_ultra_d X D V)
    (hfX : M.mem f X) (hgX : M.mem g X) (hf : Fn0_d D X f) (hg : Fn0_d D X g)
    (left : Js_measure_short_value_d ω X κ L a f f')
    (right : Js_measure_short_value_d ω X κ L a g g') :
    (Rp_eq_d X V f g ↔ Rp_eq_d X U f' g') ∧
    (Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X V R f g ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R f' g') := by
  obtain_dep ⟨_, m, _, D₁, t, ha₁, sp₁, ht, cf⟩ := left
  obtain_dep ⟨_, k, _, D₂, s, ha₂, sp₂, hs, cg⟩ := right
  have em := ha₁.domain_eq_l Z.1 ha
  have ek := ha₂.domain_eq_l Z.1 ha
  subst m k
  have e₁ := Z.1.eq_of_same_members D₁ D fun z => (sp₁ z).trans (space z).symm
  have e₂ := Z.1.eq_of_same_members D₂ D fun z => (sp₂ z).trans (space z).symm
  subst D₁ D₂
  have st := js_measure_short_projection_unique_l Z ha space hs ht
  subst s
  obtain_dep ⟨c, model⟩ := source.code
  have hDX := source.space_mem_l Z hn space
  have sf := source.function_l Z hfX hf
  have sg := source.function_l Z hgX hg
  have point (b : Bool) x z (xz : Rd_entry_d x z t) :
      Rp_atom_d (kp_pair_l (ZF.modelsKP Z)) b X R f g z ↔ Rp_atom_d (kp_pair_l (ZF.modelsKP Z)) b X R f' g' x := by
    have ef (v : M.Domain) : Rd_entry_d x v f' ↔ Rd_entry_d z v f :=
      cf.value_l (x := v) ht.2.1 hf xz
    have eg (w : M.Domain) : Rd_entry_d x w g' ↔ Rd_entry_d z w g :=
      cg.value_l (x := w) ht.2.1 hg xz
    exact ⟨fun ⟨v, hv, w, hw, zv, zw, rel⟩ => ⟨v, hv, w, hw, (ef v).mpr zv, (eg w).mpr zw, rel⟩,
      fun ⟨v, hv, w, hw, xv, xw, rel⟩ => ⟨v, hv, w, hw, (ef v).mp xv, (eg w).mp xw, rel⟩⟩
  obtain_dep ⟨A, hA, eA⟩ := sc_equalizer_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive model source.theory hDX sf hgX
  have equal z : M.mem z A ↔ M.mem z D ∧ Rp_atom_d (kp_pair_l (ZF.modelsKP Z)) true X R f g z :=
    (eA z).trans (and_congr_right fun _ =>
      ⟨fun ⟨v, hv, fv, gv⟩ => ⟨v, hv, v, hv, fv, gv, rfl⟩,
        fun ⟨v, hv, w, _, fv, gw, eq⟩ => ⟨v, hv, fv, eq.symm ▸ gw⟩⟩)
  obtain_dep ⟨B, hB, rB⟩ := sc_member_trace_l Z source.omega source.transitive model source.theory hDX sf sg
  have eq := js_measure_short_large_l Z source ha space ht component ultraU ultraV hA equal (point true)
  have rel := js_measure_short_large_l Z source ha space ht component ultraU ultraV hB rB (point false)
  exact ⟨(rp_atom_eq_l (kp_pair_l (ZF.modelsKP Z)) (R := R)).symm.trans (eq.trans (rp_atom_eq_l (kp_pair_l (ZF.modelsKP Z)) (R := R))), rel⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
