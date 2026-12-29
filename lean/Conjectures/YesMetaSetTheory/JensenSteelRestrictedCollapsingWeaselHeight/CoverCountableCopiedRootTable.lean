import Conjectures.YesMetaSetTheory.JensenSteelRestrictedCollapsingWeaselHeight.CoverCountableCopiedRootCoordinate
import Conjectures.YesMetaSetTheory.JensenSteelRestrictedCollapsingWeaselHeight.CoverCountableRootSupportAmalgamation
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

/-! # §5.22 复制根对象的统一内部表

第 62 轮的逐坐标公式在固定普通代表行与候选函数时给出唯一根对象。
本文件先把所有实际行 `R × D` 与坐标 `ω` 的乘积作为定义域，在目标源内
统一收集这一有界公式，得到一张 `(行, 坐标) → X` 的单一函数图。随后从
统一表抽取任意实际行，并把该行函数送入正度归约的有限支撑 amalgamation。
定义域 `R × D × ω` 与值域 `X` 都保留在目标源 `C'` 中。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ jcrt_round62_parameter_value_delta_l {d}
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

private theoremₛ jcrt_round62_root_choice_delta_l {d}
    (ω V L X f s D S C U Params P Proj A Len RowParams PA PB PG PJ u r i x : Term d) :
    (jcrp_copied_root_choice_m ω V L X f s D S C U Params P Proj
      A Len RowParams PA PB PG PJ u r i x).IsDelta0 := by
  refine .existsMem _ (?_)
  refine .conj (rd_entry0_delta_l ..) ?_
  exact .disj
    (.conj (.mem ..) (jcrt_round62_parameter_value_delta_l ..))
    (.conj (.neg (.mem ..)) (.atom ..))

/-- 所有实际普通代表行与候选函数的统一坐标选择公式。 -/
set_predicate Jcrt_copied_table_choice_d / jcrt_copied_table_choice_m
    (W RepR ω V L X f D S C U Params P Proj A Len RowParams PA PB PG PJ u q x)
    in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ w ∈ W, ∃ i ∈ ω, ∃ r ∈ RepR, ∃ s ∈ D,
    kpair0_sat_l(w, r, s) ∧ kpair0_sat_l(q, w, i) ∧
      Jcrp_copied_root_choice_d(ω, V, L, X, f, s, D, S, C, U,
        Params, P, Proj, A, Len, RowParams, PA, PB, PG, PJ, u, r, i, x)⟫

private theoremₛ jcrt_copied_table_choice_delta_l {d}
    (W RepR ω V L X f D S C U Params P Proj A Len RowParams PA PB PG PJ u q x : Term d) :
    (jcrt_copied_table_choice_m W RepR ω V L X f D S C U Params P Proj
      A Len RowParams PA PB PG PJ u q x).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (?_))))
  exact .conj (kpair0_delta_l ..)
    (.conj (kpair0_delta_l ..) (jcrt_round62_root_choice_delta_l ..))

private theoremₛ jcrt_copied_root_choice_total_l
    {ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u r s i : M.Domain}
    (table : Js_countable_formula_environment_table_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (hr : M.mem r R) (hs : M.mem s D) (_hi : M.mem i ω) :
    ∃ x, M.mem x X ∧
      Jcrp_copied_root_choice_d ω V L X f s D S C U Params P Proj
        A Len RowParams PA PB PG PJ u r i x := by
  obtain_dep ⟨n, v, hfinite⟩ := jcf_finite_assignment_exists_l Z table hr hs
  obtain_dep ⟨rn, fv, readV⟩ := hfinite
  have hn : M.mem n ω := (table.lengths.bound_l rn).2
  by_cases hin : M.mem i n
  · obtain_dep ⟨x, hx, hix⟩ := fv.2.1 i hin
    exact ⟨x, (fv.bound_l hix).2, n, hn, rn, Or.inl ⟨hin,
      (jcrp_copied_parameter_value_iff_l Z table).mpr ((readV i hin x).mp hix)⟩⟩
  · exact ⟨u, table.base, n, hn, rn, Or.inr ⟨hin, rfl⟩⟩

private theoremₛ jcrt_copied_root_choice_unique_l
    {ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u r s i x y : M.Domain}
    (table : Js_countable_formula_environment_table_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (hx : Jcrp_copied_root_choice_d ω V L X f s D S C U Params P Proj
      A Len RowParams PA PB PG PJ u r i x)
    (hy : Jcrp_copied_root_choice_d ω V L X f s D S C U Params P Proj
      A Len RowParams PA PB PG PJ u r i y) : x = y := by
  obtain_dep ⟨m, _, rm, hchoice⟩ := hx
  obtain_dep ⟨m', _, rm', hchoice'⟩ := hy
  have sameM : m' = m :=
    (fn0_function_l (ZF.modelsKP Z) table.lengths).1.2 r m' m rm' rm
  subst m'
  rcases hchoice with ⟨hin, hvalue⟩ | ⟨hin, rfl⟩ <;>
    rcases hchoice' with ⟨hin', hvalue'⟩ | ⟨hin', rfl⟩
  · exact jcf_parameter_value_unique_l Z table
      ((jcrp_copied_parameter_value_iff_l Z table).mp hvalue)
      ((jcrp_copied_parameter_value_iff_l Z table).mp hvalue')
  · exact (hin' hin).elim
  · exact (hin hin').elim
  · rfl

/-- 在单一内部图中收集全部实际行与坐标上的复制根对象。

`W` 是实际普通代表行空间 `RepR × D`，`WI` 是 `W × ω`。图中的每个
索引解码为真实代表行、候选函数与坐标；读法恰好是第 62 轮有界公式，
唯一性用于证明统一化后的图没有遗漏任何索引。 -/
theoremₛ js_countable_copied_root_table_l
    {ω κ Ksrc C' R' c' V L X RepR D S C U A Len Params RowParams
      P PA PB PG Proj PJ f u : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Ksrc C' R')
    (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (table : Js_countable_formula_environment_table_d
      Z ω V L X RepR D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (hV : M.mem V C') (hL : M.mem L C') (hX : M.mem X C')
    (hRepR : M.mem RepR C') (hD : M.mem D C') (hS : M.mem S C')
    (hC : M.mem C C') (hU : M.mem U C') (hParams : M.mem Params C')
    (hP : M.mem P C') (hProj : M.mem Proj C') (hA : M.mem A C')
    (hLen : M.mem Len C') (hRowParams : M.mem RowParams C')
    (hPA : M.mem PA C') (hPB : M.mem PB C') (hPG : M.mem PG C')
    (hPJ : M.mem PJ C') (hf : M.mem f C') :
    ∃ W WI Roots, M.mem W C' ∧ M.mem WI C' ∧ M.mem Roots C' ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) W RepR D ∧ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) WI W ω ∧
      Fn0_d WI X Roots ∧
      ∀ q x, Rd_entry_d q x Roots ↔ M.mem q WI ∧
        Jcrt_copied_table_choice_d W RepR ω V L X f D S C U Params P Proj
          A Len RowParams PA PB PG PJ u q x := by
  classical
  have hu : M.mem u C' := target.transitive X hX u table.base
  obtain_dep ⟨W, hW, product⟩ :=
    (target.algebra_l (ZF.modelsKP Z)).product RepR D hRepR hD
  obtain_dep ⟨WI, hWI, productWI⟩ :=
    (target.algebra_l (ZF.modelsKP Z)).product W ω hW target.omega_mem
  let ρ : Env M 22 :=
    ⟨Fin.cases W
      (Fin.cases RepR
        (Fin.cases ω
          (Fin.cases V
            (Fin.cases L
              (Fin.cases X
                (Fin.cases f
                  (Fin.cases D
                    (Fin.cases S
                      (Fin.cases C
                        (Fin.cases U
                          (Fin.cases Params
                            (Fin.cases P
                              (Fin.cases Proj
                                (Fin.cases A
                                  (Fin.cases Len
                                    (Fin.cases RowParams
                                      (Fin.cases PA
                                        (Fin.cases PB
                                          (Fin.cases PG
                                            (Fin.cases PJ (fun _ => u))))))))))))))))))))),
      fun _ => W⟩
  let φ : BinarySchema 22 := {
    code := closedₛ jcrt_copied_table_choice_m (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
      (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14)
      (.bound 15) (.bound 16) (.bound 17) (.bound 18) (.bound 19)
      (.bound 20) (.bound 21) (.bound 22) (.bound 23) (.bound 1) .newest }
  have read (q x : M.Domain) : φ.denote ρ q x ↔
      Jcrt_copied_table_choice_d W RepR ω V L X f D S C U Params P Proj
        A Len RowParams PA PB PG PJ u q x := by
    simp only [φ, schema_eval, jcrt_copied_table_choice_sat_l Z.1]
    rfl
  have total : ∀ q, M.mem q WI → ∃ x, M.mem x X ∧ φ.denote ρ q x := by
    intro q hq
    obtain_dep ⟨w, hw, i, hi, hqwi⟩ := (productWI q).mp hq
    obtain_dep ⟨r, hr, s, hs, hwrs⟩ := (product w).mp hw
    obtain_dep ⟨x, hx, hchoice⟩ := jcrt_copied_root_choice_total_l Z table hr hs hi
    exact ⟨x, hx, (read q x).mpr ⟨w, hw, i, hi, r, hr, s, hs, hwrs, hqwi, hchoice⟩⟩
  have unique : ∀ q x y, φ.denote ρ q x → φ.denote ρ q y → x = y := by
    intro q x y hx hy
    obtain_dep ⟨w, _, i, _, r, _, s, _, hwrs, hqwi, hchoice⟩ := (read q x).mp hx
    obtain_dep ⟨w', _, i', _, r', _, s', _, hwrs', hqwi', hchoice'⟩ := (read q y).mp hy
    obtain_dep ⟨rfl, rfl⟩ := kpair_injective_l M hqwi' hqwi
    obtain_dep ⟨rfl, rfl⟩ := kpair_injective_l M hwrs' hwrs
    exact jcrt_copied_root_choice_unique_l Z table hchoice hchoice'
  obtain_dep ⟨Roots, hRoots, roots, spec⟩ :=
    sc_uniform_source_l Z target.omega target.transitive mc' target.theory φ
      (by simp only [schema_read, φ]; exact jcrt_copied_table_choice_delta_l ..)
      ρ (Fin.cases hW (Fin.cases hRepR (Fin.cases target.omega_mem (Fin.cases hV
        (Fin.cases hL (Fin.cases hX (Fin.cases hf (Fin.cases hD (Fin.cases hS
        (Fin.cases hC (Fin.cases hU (Fin.cases hParams (Fin.cases hP (Fin.cases hProj
        (Fin.cases hA (Fin.cases hLen (Fin.cases hRowParams (Fin.cases hPA (Fin.cases hPB
        (Fin.cases hPG (Fin.cases hPJ (fun _ => hu))))))))))))))))))))))
      hWI hX total
  have rootsRead (q x : M.Domain) : Rd_entry_d q x Roots ↔ M.mem q WI ∧
      Jcrt_copied_table_choice_d W RepR ω V L X f D S C U Params P Proj
        A Len RowParams PA PB PG PJ u q x := by
    constructor
    · intro hqx
      exact ⟨(roots.bound_l hqx).1, (read q x).mp (spec q x hqx)⟩
    · rintro ⟨hq, hchoice⟩
      obtain_dep ⟨x', _, hqx'⟩ := roots.2.1 q hq
      have sameX : x' = x := unique q x' x (spec q x' hqx') ((read q x).mpr hchoice)
      subst x'
      exact hqx'
  exact ⟨W, WI, Roots, hW, hWI, hRoots, product, productWI, roots, rootsRead⟩

private set_predicate Jcrt_row_value_d / jcrt_row_value_m (WI Roots w i x) in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ q ∈ WI, kpair0_sat_l(q, w, i) ∧ rd_entry0_sat_l(q, x, Roots)⟫

private theoremₛ jcrt_row_value_delta_l {d} (WI Roots w i x : Term d) :
    (jcrt_row_value_m WI Roots w i x).IsDelta0 := by
  exact .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

/-- 从统一表抽取一个实际普通代表行的根对象枚举。 -/
theoremₛ js_countable_copied_root_row_l
    {ω κ Ksrc C' R' c' V L X RepR D S C U A Len Params RowParams
      P PA PB PG Proj PJ f u W WI Roots : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Ksrc C' R')
    (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (hX : M.mem X C') (hW : M.mem W C') (hWI : M.mem WI C')
    (hRoots : M.mem Roots C')
    (productWI : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) WI W ω)
    (roots : Fn0_d WI X Roots)
    (rootsRead : ∀ q x, Rd_entry_d q x Roots ↔ M.mem q WI ∧
      Jcrt_copied_table_choice_d W RepR ω V L X f D S C U Params P Proj
        A Len RowParams PA PB PG PJ u q x)
    (w : M.Domain) (hw : M.mem w W) :
    ∃ RowRoots, M.mem RowRoots C' ∧ Fn0_d ω X RowRoots ∧
      ∀ i x, Rd_entry_d i x RowRoots ↔ M.mem i ω ∧
        ∃ r s, M.mem r RepR ∧ M.mem s D ∧ KPair_d M w r s ∧
          Jcrp_copied_root_choice_d ω V L X f s D S C U Params P Proj
            A Len RowParams PA PB PG PJ u r i x := by
  classical
  let ρ : Env M 3 := ⟨Fin.cases w (Fin.cases Roots (fun _ => WI)), fun _ => Roots⟩
  let φ : BinarySchema 3 := {
    code := closedₛ jcrt_row_value_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read (i x : M.Domain) : φ.denote ρ i x ↔
      ∃ q, M.mem q WI ∧ KPair_d M q w i ∧ Rd_entry_d q x Roots := by
    simp only [φ, schema_eval, jcrt_row_value_sat_l Z.1]
    rfl
  have total : ∀ i, M.mem i ω → ∃ x, M.mem x X ∧ φ.denote ρ i x := by
    intro i hi
    obtain_dep ⟨q, hq⟩ := (kp_pair_l (ZF.modelsKP Z)).total w i
    have hqWI : M.mem q WI := (productWI q).mpr ⟨w, hw, i, hi, hq⟩
    obtain_dep ⟨x, hx, hqx⟩ := roots.2.1 q hqWI
    exact ⟨x, hx, (read i x).mpr ⟨q, hqWI, hq, hqx⟩⟩
  have unique : ∀ i x y, φ.denote ρ i x → φ.denote ρ i y → x = y := by
    intro i x y hx hy
    obtain_dep ⟨q, _, hq, hqx⟩ := (read i x).mp hx
    obtain_dep ⟨q', _, hq', hq'y⟩ := (read i y).mp hy
    have sameQ : q' = q := kpair_unique_l M Z.1 hq' hq
    subst q'
    exact (fn0_function_l (ZF.modelsKP Z) roots).1.2 q x y hqx hq'y
  obtain_dep ⟨RowRoots, hRowRoots, rowRoots, spec⟩ :=
    sc_uniform_source_l Z target.omega target.transitive mc' target.theory φ
      (by simp only [schema_read, φ]; exact jcrt_row_value_delta_l ..)
      ρ (Fin.cases (target.transitive W hW w hw) (Fin.cases hRoots (fun _ => hWI))) target.omega_mem hX total
  refine ⟨RowRoots, hRowRoots, rowRoots, ?_⟩
  intro i x
  constructor
  · intro hix
    obtain_dep ⟨q, _, hqwi, hqx⟩ := (read i x).mp (spec i x hix)
    obtain_dep ⟨hqWI, w', _, i', hi', r, hr, s, hs, hwrs, hqwi', hchoice⟩ :=
      (rootsRead q x).mp hqx
    obtain_dep ⟨rfl, rfl⟩ := kpair_injective_l M hqwi' hqwi
    exact ⟨hi', r, s, hr, hs, hwrs, hchoice⟩
  · rintro ⟨hi, r, s, hr, hs, hwrs, hchoice⟩
    obtain_dep ⟨q, hqwi⟩ := (kp_pair_l (ZF.modelsKP Z)).total w i
    have hqWI : M.mem q WI := (productWI q).mpr ⟨w, hw, i, hi, hqwi⟩
    have hqx : Rd_entry_d q x Roots := (rootsRead q x).mpr ⟨hqWI,
      w, hw, i, hi, r, hr, s, hs, hwrs, hqwi, hchoice⟩
    have htruth : φ.denote ρ i x := (read i x).mpr ⟨q, hqWI, hqwi, hqx⟩
    obtain_dep ⟨x', _, hix'⟩ := rowRoots.2.1 i hi
    have htruth' : φ.denote ρ i x' := spec i x' hix'
    have sameX : x' = x := unique i x' x htruth' htruth
    subst x'
    exact hix'

/-- 统一复制根表在正度归约中的实际消费者。

先构造统一表，再抽取给定实际行 `w` 的根对象函数；最后把该函数送入
`positive_root_component_support_relation_l`。`rootEnum` 只陈述已有环境
枚举对复制根值的读回，不提供本定理正在构造的统一图或行枚举。 -/
theoremₛ js_countable_copied_root_table_component_support_l
    {ω κ Ksrc C' R' c' V L X RepR D S C U A Len Params RowParams
      P PA PB PG Proj PJ f u J CompR FamilySpace Coords Families Supports
      Rows enum A' PairPool Cand₀ w : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Ksrc C' R')
    (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (table : Js_countable_formula_environment_table_d
      Z ω V L X RepR D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (hω : M.IsOmega ω) (ωL : M.MemberSubset ω L)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S) (supportRows : Fn0_d ω S Supports)
    (hL : M.mem L C') (hS : M.mem S C') (hV : M.mem V C')
    (hA' : M.mem A' C') (hCand₀ : M.mem Cand₀ C') (hX : M.mem X C')
    (hJ : M.mem J C') (hCompR : M.mem CompR C')
    (hFamilySpace : M.mem FamilySpace C') (hCoords : M.mem Coords C')
    (hFamilies : M.mem Families C') (hRepR : M.mem RepR C')
    (hD : M.mem D C') (hC : M.mem C C') (hU : M.mem U C')
    (hParams : M.mem Params C') (hP : M.mem P C') (hProj : M.mem Proj C')
    (hA : M.mem A C') (hLen : M.mem Len C') (hRowParams : M.mem RowParams C')
    (hPA : M.mem PA C') (hPB : M.mem PB C') (hPG : M.mem PG C')
    (hPJ : M.mem PJ C') (hf : M.mem f C') (hVC : M.MemberSubset V C')
    (rowPair : ∃ r s, M.mem r RepR ∧ M.mem s D ∧ KPair_d M w r s)
    (rootGraph : Fn0_d X V J)
    (familyCoords : Fn0_d ω CompR Coords)
    (familyGraphs : Fn0_d ω FamilySpace Families)
    (familyFunctions : ∀ i F, Rd_entry_d i F Families → Fn0_d CompR V F)
    (measure : ∀ i r a F x y,
      (∃ r₀ s₀, M.mem r₀ RepR ∧ M.mem s₀ D ∧ KPair_d M w r₀ s₀ ∧
        Jcrp_copied_root_choice_d ω V L X f s₀ D S C U Params P Proj
          A Len RowParams PA PB PG PJ u r₀ i r) →
      Rd_entry_d r x J →
      Rd_entry_d i a Coords → Rd_entry_d i F Families →
      Rd_entry_d a y F → M.mem x y)
    (mark : ∀ i a F y,
      Rd_entry_d i a Coords → Rd_entry_d i F Families →
      Rd_entry_d a y F → M.mem y A')
    (enumFn : Fn0_d ω Rows enum)
    (rootEnum : ∀ i r x,
      (∃ r₀ s₀, M.mem r₀ RepR ∧ M.mem s₀ D ∧ KPair_d M w r₀ s₀ ∧
        Jcrp_copied_root_choice_d ω V L X f s₀ D S C U Params P Proj
          A Len RowParams PA PB PG PJ u r₀ i r) →
      Rd_entry_d r x J → Rd_entry_d i x enum)
    (power : M.IsPowerSetOf Cand₀ PairPool)
    (pool : ∀ a b, M.mem a ω → M.mem b V → ∀ p,
      KPair_d M p a b → M.mem p PairPool) :
    ∃ supportRel Bound, M.mem supportRel C' ∧ M.mem Bound C' ∧
      (∀ i, M.mem i ω → ∃ g, Rd_entry_d i g supportRel) ∧
      (∀ i g, M.mem i ω → Rd_entry_d i g supportRel →
        ∃ q k l x y, M.mem q ω ∧ Fn0_d q C' g ∧
          Rd_entry_d k x g ∧ Rd_entry_d l y g ∧ Rd_entry_d i x enum ∧
          M.mem x y ∧ M.mem y A') ∧
      (∀ i x, M.mem i ω → Rd_entry_d i x enum →
        M.mem x Bound ∧ ∃ y, M.mem y Bound ∧ M.mem x y ∧ M.mem y A') := by
  obtain_dep ⟨W, WI, Roots, hW, hWI, hRoots, product, productWI, roots, rootsRead⟩ :=
    js_countable_copied_root_table_l Z target mc' table hV hL hX hRepR hD hS hC hU
      hParams hP hProj hA hLen hRowParams hPA hPB hPG hPJ hf
  have hw : M.mem w W := by
    obtain_dep ⟨r, s, hr, hs, hwrs⟩ := rowPair
    exact (product w).mpr ⟨r, hr, s, hs, hwrs⟩
  obtain_dep ⟨RowRoots, hRowRoots, rowRoots, rowRead⟩ :=
    js_countable_copied_root_row_l Z target mc' hX hW hWI hRoots productWI roots rootsRead w hw
  have rootEnumRow : ∀ i r x,
      Rd_entry_d i r RowRoots → Rd_entry_d r x J → Rd_entry_d i x enum := by
    intro i r x hir hrx
    obtain_dep ⟨r₀, s₀, hr₀, hs₀, hwr₀, hchoice⟩ := ((rowRead i r).mp hir).2
    exact rootEnum i r x ⟨r₀, s₀, hr₀, hs₀, hwr₀, hchoice⟩ hrx
  have measureRow : ∀ i r a F x y,
      Rd_entry_d i r RowRoots → Rd_entry_d r x J →
      Rd_entry_d i a Coords → Rd_entry_d i F Families →
      Rd_entry_d a y F → M.mem x y := by
    intro i r a F x y hir hrx hia hiF hay
    obtain_dep ⟨r₀, s₀, hr₀, hs₀, hwr₀, hchoice⟩ := ((rowRead i r).mp hir).2
    exact measure i r a F x y ⟨r₀, s₀, hr₀, hs₀, hwr₀, hchoice⟩ hrx hia hiF hay
  exact positive_root_component_support_relation_l Z target mc' hω ωL supports supportRows
    hL hS hV hA' hCand₀ hX hRowRoots hJ hCompR hFamilySpace hCoords hFamilies hVC
    rowRoots rootGraph familyCoords familyGraphs familyFunctions measureRow mark enumFn
    rootEnumRow power pool

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
