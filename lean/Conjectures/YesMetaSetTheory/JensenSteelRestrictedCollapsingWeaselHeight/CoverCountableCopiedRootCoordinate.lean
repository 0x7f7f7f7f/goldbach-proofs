import Conjectures.YesMetaSetTheory.JensenSteelRestrictedCollapsingWeaselHeight.CoverCountableRootSupportAmalgamation
import Conjectures.YesMetaSetTheory.JensenSteelCountableRepresentativeProjectionTable.CoverCountableRepresentativeProjectionTable

/-! # §5.22 复制根坐标的实际代表生产

普通代表行的每个有限参数坐标已经带有实际支撑、有限投影和候选求值。
本文件把这些逐坐标数据在目标源内统一化为一条根对象枚举，再消费现有根值表。
枚举在有限定义域内读取原参数值，在域外读取原表基点；不预给 `Families` 或
`Coords`，也不把任意根图当作由本定理构造出的数据。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate_rule jcrp_eq := Formula.satisfies_extensionalEq_iff_eq

/-- 将原参数值公式的无界见证替换为代表表已经给出的有界载体。
各成员界分别由 `supports`、`parameters`、`row_spec`、三张 entry 表和
`entry_projections` 读出。 -/
set_predicate Jcrp_copied_parameter_value_d / jcrp_copied_parameter_value_m
    (ω V L X f s D S C U Params P Proj A Len RowParams PA PB PG PJ r n i x)
    in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ a ∈ S, ∃ p ∈ Params, ∃ e ∈ P, ∃ b ∈ S, ∃ T ∈ C,
    ∃ h ∈ U, ∃ q ∈ Proj, ∃ m ∈ ω, ∃ t ∈ T,
    rd_entry0_sat_l(r, a, A) ∧ rd_entry0_sat_l(r, n, Len) ∧ rd_entry0_sat_l(r, p, RowParams) ∧
    rd_entry0_sat_l(i, e, p) ∧ rd_entry0_sat_l(e, b, PA) ∧ rd_entry0_sat_l(e, T, PB) ∧
    rd_entry0_sat_l(e, h, PG) ∧ rd_entry0_sat_l(e, q, PJ) ∧
    m ∈ ω ∧ Fn0_d(m, ω, q) ∧ cp0_sat_l(m, ω, L, q, f, b) ∧
    (∀ x ∈ b, x ∈ a) ∧
    s ∈ D ∧ Fn0_d(ω, V, s) ∧
    cp0_sat_l(m, ω, V, q, s, t) ∧ t ∈ T ∧ rd_entry0_sat_l(t, x, h)⟫

private theoremₛ jcrp_copied_parameter_value_delta_l {d}
    (ω V L X f s D S C U Params P Proj A Len RowParams PA PB PG PJ r n i x : Term d) :
    (jcrp_copied_parameter_value_m ω V L X f s D S C U Params P Proj
      A Len RowParams PA PB PG PJ r n i x).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (?_)))))))))
  refine .conj (rd_entry0_delta_l ..) ?_
  refine .conj (rd_entry0_delta_l ..) ?_
  refine .conj (rd_entry0_delta_l ..) ?_
  refine .conj (rd_entry0_delta_l ..) ?_
  refine .conj (rd_entry0_delta_l ..) ?_
  refine .conj (rd_entry0_delta_l ..) ?_
  refine .conj (rd_entry0_delta_l ..) ?_
  refine .conj (rd_entry0_delta_l ..) ?_
  refine .conj (.mem ..) ?_
  refine .conj (fn0_delta_l ..) ?_
  refine .conj (cp0_delta_l ..) ?_
  refine .conj (.forallMem _ (.mem ..)) ?_
  refine .conj (.mem ..) ?_
  refine .conj (fn0_delta_l ..) ?_
  refine .conj (cp0_delta_l ..) ?_
  refine .conj (.mem ..) ?_
  exact rd_entry0_delta_l ..

theoremₛ jcrp_copied_parameter_value_iff_l
    {ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u r s n i x : M.Domain}
    (table : Js_countable_formula_environment_table_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u) :
    Jcrp_copied_parameter_value_d ω V L X f s D S C U Params P Proj
      A Len RowParams PA PB PG PJ r n i x ↔
    Jcf_parameter_value_d ω V L X f s D A Len RowParams PA PB PG PJ r n i x := by
  constructor
  · intro hbound
    obtain_dep ⟨a, ha, p, hp, e, he, b, hb, T, hT, h, hh, q, hq, m, hm, t, ht,
      ra, rn, rp, ie, eb, eT, eh, eq, hm', fq, qb, subBA, hs, fs, eval, htT, hx⟩ := hbound
    exact ⟨a, p, e, b, T, h, q, m, t, ra, rn, rp, ie, eb, eT, eh, eq, hm', fq, qb,
      subBA, hs, fs, eval, htT, hx⟩
  · intro hvalue
    obtain_dep ⟨a, p, e, b, T, h, q, m, t, ra, rn, rp, ie, eb, eT, eh, eq, hm, fq, qb,
      subBA, hs, fs, eval, htT, hx⟩ := hvalue
    have ha : M.mem a S := (table.supports.bound_l ra).2
    have hp : M.mem p Params := (table.parameters.bound_l rp).2
    have he : M.mem e P := ((table.row_spec r n p rn rp).bound_l ie).2
    have hb : M.mem b S := (table.entry_supports.bound_l eb).2
    have hT : M.mem T C := (table.entry_tests.bound_l eT).2
    have hh : M.mem h U := (table.entry_functions.bound_l eh).2
    have hq : M.mem q Proj := (table.entry_projections.bound_l eq).2
    exact ⟨a, ha, p, hp, e, he, b, hb, T, hT, h, hh, q, hq, m, hm, t, htT,
      ra, rn, rp, ie, eb, eT, eh, eq, hm, fq, qb, subBA, hs, fs, eval, htT, hx⟩

/-- 一条普通代表行在坐标 `i` 上选出的实际根对象。
有限定义域内必须是该行的参数值；定义域外必须取原表基点。 -/
set_predicate Jcrp_copied_root_choice_d / jcrp_copied_root_choice_m
    (ω V L X f s D S C U Params P Proj A Len RowParams PA PB PG PJ u r i x)
    in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ n ∈ ω, rd_entry0_sat_l(r, n, Len) ∧
    ((i ∈ n ∧ Jcrp_copied_parameter_value_d(ω, V, L, X, f, s, D, S, C, U,
      Params, P, Proj, A, Len, RowParams, PA, PB, PG, PJ, r, n, i, x)) ∨
     (i ∉ n ∧ jcrp_eq(x, u)))⟫

private theoremₛ jcrp_copied_root_choice_delta_l {d}
    (ω V L X f s D S C U Params P Proj A Len RowParams PA PB PG PJ u r i x : Term d) :
    (jcrp_copied_root_choice_m ω V L X f s D S C U Params P Proj
      A Len RowParams PA PB PG PJ u r i x).IsDelta0 := by
  refine .existsMem _ (?_)
  refine .conj (rd_entry0_delta_l ..) ?_
  exact .disj
    (.conj (.mem ..) (jcrp_copied_parameter_value_delta_l ..))
    (.conj (.neg (.mem ..)) (.atom ..))

/-- 从原普通代表行和已建投影表实际生产根对象枚举及根值表。

`Jcf_parameter_value_d` 的见证包含原支撑 `b`、有限投影 `q` 及其定义域 `m`，
并包含 `Cp0_d m ω L q f b` 和候选函数上的实际求值。因而不是把任意
`Families/Coords` 行作为输入。 -/
theoremₛ js_countable_copied_root_coordinate_l
    {ω κ Ksrc C' R' c' V L X R D S C U A Len Params RowParams
      P PA PB PG Proj PJ f u r s J : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Ksrc C' R')
    (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (table : Js_countable_formula_environment_table_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (hr : M.mem r R) (hs : M.mem s D)
    (hV : M.mem V C') (hL : M.mem L C') (hX : M.mem X C')
    (hR : M.mem R C') (hD : M.mem D C') (hS : M.mem S C')
    (hC : M.mem C C') (hU : M.mem U C') (hParams : M.mem Params C')
    (hP : M.mem P C') (hProj : M.mem Proj C') (hA : M.mem A C')
    (hLen : M.mem Len C') (hRowParams : M.mem RowParams C')
    (hPA : M.mem PA C') (hPB : M.mem PB C') (hPG : M.mem PG C')
    (hPJ : M.mem PJ C') (hf : M.mem f C') (hJ : M.mem J C')
    (rootGraph : Fn0_d X V J) :
    ∃ Roots RootValues, M.mem Roots C' ∧ M.mem RootValues C' ∧
      Fn0_d ω X Roots ∧ Fn0_d ω V RootValues ∧
      (∀ i x, Rd_entry_d i x Roots ↔ M.mem i ω ∧
        Jcrp_copied_root_choice_d ω V L X f s D S C U Params P Proj
          A Len RowParams PA PB PG PJ u r i x) ∧
      (∀ i x, Rd_entry_d i x RootValues ↔
        ∃ r₀, M.mem r₀ X ∧ Rd_entry_d i r₀ Roots ∧ Rd_entry_d r₀ x J) ∧
      ∀ i x, M.mem i ω → Rd_entry_d i x RootValues →
        ∃ n r₀, Rd_entry_d r n Len ∧ Rd_entry_d i r₀ Roots ∧
          Rd_entry_d r₀ x J ∧
          ((M.mem i n ∧ Jcf_parameter_value_d ω V L X f s D A Len RowParams
            PA PB PG PJ r n i r₀) ∨ (¬ M.mem i n ∧ r₀ = u)) := by
  classical
  have hrC : M.mem r C' := target.transitive R hR r hr
  have hsC : M.mem s C' := target.transitive D hD s hs
  have hu : M.mem u C' := target.transitive X hX u table.base
  let ρ : Env M 22 :=
    ⟨Fin.cases r
      (Fin.cases u
        (Fin.cases PJ
          (Fin.cases PG
            (Fin.cases PB
              (Fin.cases PA
                (Fin.cases RowParams
                  (Fin.cases Len
                    (Fin.cases A
                      (Fin.cases Proj
                        (Fin.cases P
                          (Fin.cases Params
                            (Fin.cases U
                              (Fin.cases C
                                (Fin.cases S
                                  (Fin.cases D
                                    (Fin.cases s
                                      (Fin.cases f
                                        (Fin.cases X
                                          (Fin.cases L
                                            (Fin.cases V (fun _ => ω))))))))))))))))))))),
      fun _ => r⟩
  let φ : BinarySchema 22 := {
    code := closedₛ jcrp_copied_root_choice_m (.bound 23) (.bound 22) (.bound 21)
      (.bound 20) (.bound 19) (.bound 18) (.bound 17) (.bound 16) (.bound 15)
      (.bound 14) (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest }
  have read (i x : M.Domain) : φ.denote ρ i x ↔
      Jcrp_copied_root_choice_d ω V L X f s D S C U Params P Proj
        A Len RowParams PA PB PG PJ u r i x := by
    simp only [φ, schema_eval, jcrp_copied_root_choice_sat_l Z.1]
    rfl
  have total : ∀ i, M.mem i ω → ∃ x, M.mem x X ∧ φ.denote ρ i x := by
    intro i hi
    obtain_dep ⟨n, v, hfinite⟩ := jcf_finite_assignment_exists_l Z table hr hs
    obtain_dep ⟨rn, fv, readV⟩ := hfinite
    have hn := (table.lengths.bound_l rn).2
    by_cases hin : M.mem i n
    · obtain_dep ⟨x, hx, hix⟩ := fv.2.1 i hin
      exact ⟨x, (fv.bound_l hix).2, (read i x).mpr
        ⟨n, hn, rn, Or.inl ⟨hin, (jcrp_copied_parameter_value_iff_l Z table).mpr
          ((readV i hin x).mp hix)⟩⟩⟩
    · exact ⟨u, table.base, (read i u).mpr ⟨n, hn, rn, Or.inr ⟨hin, rfl⟩⟩⟩
  have unique : ∀ i x y, φ.denote ρ i x → φ.denote ρ i y → x = y := by
    intro i x y hx hy
    obtain_dep ⟨n, _, rn, hchoice⟩ := (read i x).mp hx
    obtain_dep ⟨n', _, rn', hchoice'⟩ := (read i y).mp hy
    have sameN : n' = n :=
      (fn0_function_l (ZF.modelsKP Z) table.lengths).1.2 r n' n rn' rn
    subst n'
    rcases hchoice with ⟨hin, hvalue⟩ | ⟨hin, rfl⟩ <;>
      rcases hchoice' with ⟨hin', hvalue'⟩ | ⟨hin', rfl⟩
    · exact jcf_parameter_value_unique_l Z table
        ((jcrp_copied_parameter_value_iff_l Z table).mp hvalue)
        ((jcrp_copied_parameter_value_iff_l Z table).mp hvalue')
    · exact (hin' hin).elim
    · exact (hin hin').elim
    · rfl
  obtain_dep ⟨Roots, hRoots, roots, spec⟩ :=
    sc_uniform_source_l Z target.omega target.transitive mc' target.theory φ
      (by simp only [schema_read, φ]; exact jcrp_copied_root_choice_delta_l ..)
      ρ (Fin.cases hrC (Fin.cases hu (Fin.cases hPJ (Fin.cases hPG
        (Fin.cases hPB (Fin.cases hPA (Fin.cases hRowParams (Fin.cases hLen
        (Fin.cases hA (Fin.cases hProj (Fin.cases hP (Fin.cases hParams
        (Fin.cases hU (Fin.cases hC (Fin.cases hS (Fin.cases hD
        (Fin.cases hsC (Fin.cases hf (Fin.cases hX (Fin.cases hL
        (Fin.cases hV (fun _ => target.omega_mem))))))))))))))))))))))
      target.omega_mem hX total
  have rootsRead (i x : M.Domain) : Rd_entry_d i x Roots ↔ M.mem i ω ∧
      Jcrp_copied_root_choice_d ω V L X f s D S C U Params P Proj
        A Len RowParams PA PB PG PJ u r i x := by
    constructor
    · intro hix
      exact ⟨(roots.bound_l hix).1, (read i x).mp (spec i x hix)⟩
    · rintro ⟨hi, hchoice⟩
      obtain_dep ⟨x', hx', hix'⟩ := roots.2.1 i hi
      have sameX : x' = x := unique i x' x (spec i x' hix') ((read i x).mpr hchoice)
      subst x'
      exact hix'
  obtain_dep ⟨RootValues, hRootValues, rootValues, rootRead⟩ :=
    js_countable_root_value_table_l Z target mc' hX hRoots hJ hV roots rootGraph
  have selected : ∀ i x, M.mem i ω → Rd_entry_d i x RootValues →
      ∃ n r₀, Rd_entry_d r n Len ∧ Rd_entry_d i r₀ Roots ∧
        Rd_entry_d r₀ x J ∧
        ((M.mem i n ∧ Jcf_parameter_value_d ω V L X f s D A Len RowParams
          PA PB PG PJ r n i r₀) ∨ (¬ M.mem i n ∧ r₀ = u)) := by
    intro i x hi hix
    obtain_dep ⟨r₀, hr₀, hir, hr₀x⟩ := (rootRead i x).mp hix
    obtain_dep ⟨n, _, rn, hchoice⟩ := ((rootsRead i r₀).mp hir).2
    have hchoice' : (M.mem i n ∧ Jcf_parameter_value_d ω V L X f s D A Len RowParams
        PA PB PG PJ r n i r₀) ∨ (¬ M.mem i n ∧ r₀ = u) := by
      rcases hchoice with ⟨hin, hvalue⟩ | ⟨hin, rfl⟩
      · exact Or.inl ⟨hin, (jcrp_copied_parameter_value_iff_l Z table).mp hvalue⟩
      · exact Or.inr ⟨hin, rfl⟩
    exact ⟨n, r₀, rn, hir, hr₀x, hchoice'⟩
  exact ⟨Roots, RootValues, hRoots, hRootValues, roots, rootValues,
    rootsRead, rootRead, selected⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
