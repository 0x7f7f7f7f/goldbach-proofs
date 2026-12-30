import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchOrdinalLimit
import YesMetaZFC.Tactic.Witness

/-! # 有限序数标号与原始分支直极限

分支商类由带标号的阶段序数给出，目标次序使用商模型的关系。
经过检验的相容有限行取并恢复初段标号，允许商模型不良基。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Js_long_ordinal_label_row_d / js_long_ordinal_label_row_m
    (α O V enumeration n row) in M using Z.1 :=
  ⟪∃ D, fn0_sat_l(D, O, row) ∧
    (∀ x, x ∈ D ↔ x ∈ α ∧ ∃ i ∈ n, rd_entry0_sat_l(i, x, enumeration)) ∧
    (∀ x y a b, rd_entry0_sat_l(x, a, row) → rd_entry0_sat_l(y, b, row) →
      (x ∈ y ↔ rd_entry0_sat_l(a, b, V)))⟫

section
include Z

/-- 编码全部通过检验的行。第一坐标为有限长度，第二坐标为相应标号图。 -/
theoremₛ js_long_ordinal_label_tests_l {ω α O V enumeration : M.Domain} :
    ∃ tests, ∀ n row, Rd_entry_d n row tests ↔
      M.mem n ω ∧ Js_long_ordinal_label_row_d α O V enumeration n row := by
  obtainₛ pairs, pairRead := ⟪α × O⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ pool, poolRead := ⟪𝒫(pairs)⟫ via Z
  obtainₛ codes, codeRead := ⟪ω × pool⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ tests, read := ⟪p ∈ codes | ∃ n row,
    kpair0_sat_l(p, n, row) ∧ js_long_ordinal_label_row_sat_l(α, O, V, enumeration, n, row)⟫
  refine ⟨tests, fun n row => ⟨?_, ?_⟩⟩
  · rintro ⟨p, tag, hp⟩
    obtain_dep ⟨inCodes, i, f, tag', spec⟩ := (read p).mp hp
    obtain ⟨j, hj, g, _, tag''⟩ := (codeRead p).mp inCodes
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag tag'
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag tag''
    exact ⟨hj, spec⟩
  · rintro ⟨hn, spec⟩
    obtain_dep ⟨D, fn, domain, order⟩ := spec
    have hrow : M.mem row pool := (poolRead row).mpr (fun p hp => by
      obtain_dep ⟨x, hx, a, ha, tag⟩ := fn.1 p hp
      exact (pairRead p).mpr ⟨x, ((domain x).mp hx).1, a, ha, tag⟩)
    obtain_dep ⟨p, tag⟩ := ((kp_pair_l (ZF.modelsKP Z))).total n row
    exact ⟨p, tag, (read p).mpr ⟨(codeRead p).mpr ⟨n, hn, row, hrow, tag⟩, n, row, tag, ⟨D, fn, domain, order⟩⟩⟩

end

structure Js_long_branch_ordinals_d (B Q q C V O : M.Domain) : Prop where
  subset : M.MemberSubset O C
  representatives : ∀ a, M.mem a O ↔ ∃ i x, It_ov_d B Q q i x a
  irrefl : ∀ a, M.mem a O → ¬ Rd_entry_d a a V

/-- 从同一共尾枝的原始带标号直极限分离序数类，再构造真实有限行关系。
    原树长度可以是任意序数，比较使用原始商关系。 -/
theoremₛ js_long_branch_label_tests_l
    {ω δ T Q G B α enumeration : M.Domain}
    (hω : M.IsOmega ω)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω δ T Q G)
    (branch : It_branch_d δ T B)
    (nonempty : ∃ i, M.mem i B)
    (models : ∀ i c, Rd_entry_d i c Q → ∃ X R, Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) :
    ∃ L A p H R q c C V O tests,
      It_system_d B L Q G A p H R ∧ Di_limit_d A p H R q C V ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C V ∧
      Js_long_branch_ordinals_d B Q q C V O ∧
      ∀ n row, Rd_entry_d n row tests ↔
        M.mem n ω ∧ Js_long_ordinal_label_row_d α O V enumeration n row := by
  obtain_dep ⟨L, A, p, H, R, q, c, C, V, _, system, elementary, limit, model⟩ :=
    it_branch_data_l Z hω diagram branch nonempty
  obtainₛ O, read := ⟪a ∈ C | ∃ i x, it_ov_sat_l(B, Q, q, i, x, a)⟫
  have reps a : M.mem a O ↔ ∃ i x, It_ov_d B Q q i x a := by
    refine (read a).trans ⟨And.right, ?_⟩
    rintro ⟨i, x, hi, ox, hx, v, tag, va⟩
    exact ⟨(limit.projection.bound_l va).2, i, x, hi, ox, hx, v, tag, va⟩
  have irrefl a (ha : M.mem a O) (aa : Rd_entry_d a a V) : False := by
    obtain_dep ⟨i, x, hi, _, hx, v, tag, va⟩ := (reps a).mp ha
    obtain_dep ⟨d, X, S, hd, cp, hxX⟩ := hx
    obtain_dep ⟨X', S', md⟩ := models i d hd
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M cp md.1.1
    obtain_dep ⟨j, map, project⟩ :=
      it_stage_limit_l Z hω diagram system elementary limit model hi hd md.1
    have xa := (project x a).mpr ⟨hxX, v, tag, va⟩
    have xx := (map.relation_l (kp_pair_l (ZF.modelsKP Z)) Z hω md.1 model xa xa).mpr aa
    exact KP.mem_irrefl_d (ZF.modelsKP Z) x ((md.2 x x).mp xx).2.2
  obtain_dep ⟨tests, test⟩ :=
    js_long_ordinal_label_tests_l Z (ω := ω) (α := α) (O := O) (V := V)
      (enumeration := enumeration)
  exact ⟨L, A, p, H, R, q, c, C, V, O, tests, system, limit, model,
    ⟨fun a ha => ((read a).mp ha).1, reps, irrefl⟩, test⟩

structure Js_long_initial_height_d (α O V f : M.Domain) : Prop where
  ordinal : M.IsOrdinal α
  graph : Fn0_d α O f
  injective : ∀ x y a, Rd_entry_d x a f → Rd_entry_d y a f → x = y
  order : ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f →
    (M.mem x y ↔ Rd_entry_d a b V)
  initial : ∀ x a b, Rd_entry_d x a f → M.mem b O → Rd_entry_d b a V →
    ∃ y, Rd_entry_d y b f

section
include Z

/-- 已知初段标号时，每个有限枚举阶段有一个实际通过检验的限制图。 -/
theoremₛ Js_long_initial_height_d.row_l
    {ω α O V f enumeration tests n : M.Domain}
    (high : Js_long_initial_height_d α O V f) (hn : M.mem n ω)
    (test : ∀ i row, Rd_entry_d i row tests ↔
      M.mem i ω ∧ Js_long_ordinal_label_row_d α O V enumeration i row) :
    ∃ row, Rd_entry_d n row tests := by
  obtainₛ D, domain := ⟪x ∈ α | ∃ i ∈ n, rd_entry0_sat_l(i, x, enumeration)⟫
  have sub : M.MemberSubset D α := fun x hx => ((domain x).mp hx).1
  obtainₛ row, restriction := ⟪f ↾ D⟫ using (kp_pair_l (ZF.modelsKP Z))
  have fn := restriction.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP Z) high.graph) sub
  exact ⟨row, (test n row).mpr ⟨hn, D, fn0_of_function_l (ZF.modelsKP Z) fn, domain,
    fun x y a b xa yb => high.order x y a b
      ((restriction.2 x a).mp xa).2 ((restriction.2 y b).mp yb).2⟩⟩

/-- 每一行的定义域来自有限源枚举。随着目标枚举的检验被排到后续行，
    取并恢复一个初段等序嵌入，连同对实际并图的逐坐标回读。 -/
theoremₛ js_long_ordinal_label_union_l
    {ω α O V enumeration targetEnumeration tests F Pool : M.Domain}
    (hω : M.IsOmega ω) (hα : M.IsOrdinal α)
    (irrefl : ∀ a, M.mem a O → ¬ Rd_entry_d a a V)
    (sourceCover : ∀ x, M.mem x α → ∃ i, M.mem i ω ∧ Rd_entry_d i x enumeration)
    (targetCover : ∀ a, M.mem a O → ∃ j, M.mem j ω ∧ Rd_entry_d j a targetEnumeration)
    (table : Fn0_d ω Pool F)
    (test : ∀ n row, Rd_entry_d n row tests ↔
      M.mem n ω ∧ Js_long_ordinal_label_row_d α O V enumeration n row)
    (passes : M.MemberSubset F tests)
    (nested : ∀ n m row next, M.mem n m → Rd_entry_d n row F →
      Rd_entry_d m next F → M.MemberSubset row next)
    (checks : ∀ j b n row x a, M.mem j ω → Rd_entry_d j b targetEnumeration →
      Rd_entry_d n row F → Rd_entry_d x a row → Rd_entry_d b a V →
      ∃ m next y, Rd_entry_d m next F ∧ Rd_entry_d y b next) :
    ∃ f, Js_long_initial_height_d α O V f ∧
      ∀ x a, Rd_entry_d x a f ↔ ∃ n row, Rd_entry_d n row F ∧ Rd_entry_d x a row := by
  have valid {n row} (nr : Rd_entry_d n row F) :
      Js_long_ordinal_label_row_d α O V enumeration n row := by
    obtain_dep ⟨p, tag, hp⟩ := nr
    exact ((test n row).mp ⟨p, tag, passes p hp⟩).2
  have push {x a row next} (sub : M.MemberSubset row next) (xa : Rd_entry_d x a row) :
      Rd_entry_d x a next := by
    obtain_dep ⟨p, tag, hp⟩ := xa
    exact ⟨p, tag, sub p hp⟩
  have common {n m row next} (nr : Rd_entry_d n row F) (ms : Rd_entry_d m next F) :
      ∃ k upper, Rd_entry_d k upper F ∧ M.MemberSubset row upper ∧ M.MemberSubset next upper := by
    have hn := (table.bound_l nr).1
    have hm := (table.bound_l ms).1
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hω.members_areOrdinals (ZF.modelsKP Z) n hn)
        (hω.members_areOrdinals (ZF.modelsKP Z) m hm) with same | lt | gt
    · subst m
      have eq := (fn0_function_l (ZF.modelsKP Z) table).1.2 n row next nr ms
      subst next
      exact ⟨n, row, nr, fun _ h => h, fun _ h => h⟩
    · exact ⟨m, next, ms, nested n m row next lt nr ms, fun _ h => h⟩
    · exact ⟨n, row, nr, fun _ h => h, nested m n next row gt ms nr⟩
  have tableFunction := fn0_function_l (ZF.modelsKP Z) table
  obtain_dep ⟨D, range⟩ :=
    ZF.exists_range_of_setFunction Z (kp_pair_l (ZF.modelsKP Z)) tableFunction.1 tableFunction.2.1
  obtainₛ f, unionRead := ⟪⋃D⟫
  have entry x a : Rd_entry_d x a f ↔ ∃ n row, Rd_entry_d n row F ∧ Rd_entry_d x a row := by
    constructor
    · rintro ⟨p, tag, hp⟩
      obtain_dep ⟨row, hr, hpRow⟩ := (unionRead p).mp hp
      obtain_dep ⟨n, nr⟩ := (range row).mp hr
      exact ⟨n, row, nr, p, tag, hpRow⟩
    · rintro ⟨n, row, nr, p, tag, hp⟩
      exact ⟨p, tag, (unionRead p).mpr ⟨row, (range row).mpr ⟨n, nr⟩, hp⟩⟩
  have total x (hx : M.mem x α) : ∃ a, M.mem a O ∧ Rd_entry_d x a f := by
    obtain_dep ⟨i, hi, ix⟩ := sourceCover x hx
    obtain_dep ⟨n, successor, hn⟩ := hω.1.2 i hi
    obtain_dep ⟨row, _, nr⟩ := table.2.1 n hn
    obtain_dep ⟨E, fn, domain, _⟩ := valid nr
    have hxE := (domain x).mpr ⟨hx, i, successor.predecessor_mem, ix⟩
    obtain_dep ⟨a, ha, xa⟩ := fn.2.1 x hxE
    exact ⟨a, ha, (entry x a).mpr ⟨n, row, nr, xa⟩⟩
  have fn : Fn0_d α O f := by
    refine ⟨?_, total, ?_⟩
    · intro p hp
      obtain_dep ⟨row, hr, hpRow⟩ := (unionRead p).mp hp
      obtain_dep ⟨n, nr⟩ := (range row).mp hr
      obtain_dep ⟨E, rowFn, domain, _⟩ := valid nr
      obtain_dep ⟨x, hx, a, ha, tag⟩ := rowFn.1 p hpRow
      exact ⟨x, ((domain x).mp hx).1, a, ha, tag⟩
    · intro x _ a _ b _ xa xb
      obtain_dep ⟨n, row, nr, xr⟩ := (entry x a).mp xa
      obtain_dep ⟨m, next, ms, xs⟩ := (entry x b).mp xb
      obtain_dep ⟨k, upper, ku, first, second⟩ := common nr ms
      obtain_dep ⟨E, rowFn, _, _⟩ := valid ku
      exact (fn0_function_l (ZF.modelsKP Z) rowFn).1.2 x a b (push first xr) (push second xs)
  have order x y a b (xa : Rd_entry_d x a f) (yb : Rd_entry_d y b f) :
      M.mem x y ↔ Rd_entry_d a b V := by
    obtain_dep ⟨n, row, nr, xr⟩ := (entry x a).mp xa
    obtain_dep ⟨m, next, ms, ys⟩ := (entry y b).mp yb
    obtain_dep ⟨k, upper, ku, first, second⟩ := common nr ms
    obtain_dep ⟨E, _, _, compare⟩ := valid ku
    exact compare x y a b (push first xr) (push second ys)
  refine ⟨f, ⟨hα, fn, ?_, order, ?_⟩, entry⟩
  · intro x y a xa ya
    have no := irrefl a (fn.bound_l xa).2
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hα.mem (fn.bound_l xa).1)
        (hα.mem (fn.bound_l ya).1) with same | xy | yx
    · exact same
    · exact (no ((order x y a a xa ya).mp xy)).elim
    · exact (no ((order y x a a ya xa).mp yx)).elim
  · intro x a b xa hb ba
    obtain_dep ⟨n, row, nr, xr⟩ := (entry x a).mp xa
    obtain_dep ⟨j, hj, jb⟩ := targetCover b hb
    obtain_dep ⟨m, next, y, ms, ys⟩ := checks j b n row x a hj jb nr xr ba
    exact ⟨y, (entry y b).mpr ⟨m, next, ms, ys⟩⟩

end

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
