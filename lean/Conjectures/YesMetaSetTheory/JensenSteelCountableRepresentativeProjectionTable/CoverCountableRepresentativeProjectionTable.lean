import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableCoordinatePullback.CoverCountableCoordinates
import Conjectures.YesMetaSetTheory.JensenSteelOriginalParameterFormulaTests.CoverCountableFormulaEnvironments

/-! # §5.22 普通代表的有限投影表

普通代表只给出实际支撑、有限定义域和代表函数等原表。投影本身由共同
编号的逆因子构造；环境表、 Compat 以及原文候选分支均由第 48 轮环境定理
实际消费这些数据。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

def Jrp_increasing_d (m t : M.Domain) : Prop :=
  ∀ i j, M.mem i m → M.mem j m → M.mem i j →
    ∀ x y, Rd_entry_d i x t → Rd_entry_d j y t → M.mem x y

set_predicate_rule jrp_comp := cp0_sat_l

private set_predicate Jrp_entry_projection_d / jrp_entry_projection_m
    (ω L f PA Dom e q) in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ b m, rd_entry0_sat_l(e, b, PA) ∧ rd_entry0_sat_l(e, m, Dom) ∧
    Fn0_d(m, L, b) ∧ Fn0_d(m, ω, q) ∧ jrp_comp(m, ω, L, q, f, b)⟫

/-- 共同编号覆盖一个普通代表的有限支撑时，逐坐标抽出原来的有限投影。 -/
private theoremₛ jrp_projection_l {ω L n b f : M.Domain}
    (ff : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L) (fb : Fn0_d n L b)
    (cover : ∀ j x, Rd_entry_d j x b → ∃ k, Rd_entry_d k x f) :
    ∃ q, Fn0_d n ω q ∧ Cp0_d n ω L q f b := by
  exact ec_factor_l Z fb ff cover

/-- 普通代表的原表与不变量。投影列和 Compat 由后续构造给出，投影列在
表构造定理中由原表的有限支撑内部收集。 -/
structure Js_countable_representative_projection_data_d
    (ω V L X R D S C U A Len Params RowParams
      P PA PB PG Proj Dom f u : M.Domain) : Prop where
  candidates : ∀ s, M.mem s D → Fn0_d ω V s
  projection_space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω ω Proj
  supports : Fn0_d R S A
  lengths : Fn0_d R ω Len
  parameters : Fn0_d R Params RowParams
  row_spec : ∀ r n p, Rd_entry_d r n Len → Rd_entry_d r p RowParams →
    Fn0_d n P p
  row_cover : ∀ r a n p i e b,
    Rd_entry_d r a A → Rd_entry_d r n Len → Rd_entry_d r p RowParams →
    Rd_entry_d i e p → Rd_entry_d e b PA → M.MemberSubset b a
  entry_supports : Fn0_d P S PA
  entry_tests : Fn0_d P C PB
  entry_functions : Fn0_d P U PG
  domains : Fn0_d P ω Dom
  entry_support_domain : ∀ e m b,
    Rd_entry_d e m Dom → Rd_entry_d e b PA → Fn0_d m L b
  entry_support_cover : ∀ e m b,
    Rd_entry_d e m Dom → Rd_entry_d e b PA → Fn0_d m L b →
    ∀ j x, Rd_entry_d j x b → ∃ k, Rd_entry_d k x f
  entry_support_increasing : ∀ e m b,
    Rd_entry_d e m Dom → Rd_entry_d e b PA → Fn0_d m L b →
    Jrp_increasing_d m b
  candidates_preserve_support_order : ∀ s, M.mem s D →
    ∀ i j a b x y, Rd_entry_d i a f → Rd_entry_d j b f → M.mem a b →
      Rd_entry_d i x s → Rd_entry_d j y s → M.mem x y
  test_space : ∀ e T, Rd_entry_d e T PB → ∀ t,
    M.mem t T ↔ ∃ m, M.mem m ω ∧ Fn0_d m V t ∧ Jrp_increasing_d m t
  entry_types : ∀ e b T h,
    Rd_entry_d e b PA → Rd_entry_d e T PB → Rd_entry_d e h PG →
    ∃ Dom', Fn0_d Dom' X h ∧ M.MemberSubset T Dom'
  base : M.mem u X

/-- 从普通代表实际支撑构造有限投影列。 -/
theoremₛ js_countable_representative_projection_table_l
    {ω V L X R D S C U A Len Params RowParams
      P PA PB PG Proj Dom f u : M.Domain}
    (data : Js_countable_representative_projection_data_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj Dom f u)
    (ff : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L) :
    ∃ PJ, Js_countable_formula_environment_table_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u := by
  obtainₛ PJ, fnPJ, readPJ := ⟪e ∈ P ↦ q ∈ Proj |
    Jrp_entry_projection_d(ω, L, f, PA, Dom, e, q)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro e he
    obtain_dep ⟨m, _, dm⟩ := data.domains.2.1 e he
    obtain_dep ⟨b, _, eb⟩ := data.entry_supports.2.1 e he
    have fb := data.entry_support_domain e m b dm eb
    obtain_dep ⟨q, fq, qb⟩ := jrp_projection_l Z ff fb
      (data.entry_support_cover e m b dm eb fb)
    exact ⟨q, b, m, eb, dm, fb, fq, qb⟩
  case unique =>
    intro e _ q q' hq hq'
    obtain_dep ⟨b, m, eb, dm, fb, fq, qb⟩ := hq
    obtain_dep ⟨b', m', eb', dm', fb', fq', qb'⟩ := hq'
    have sameB := (fn0_function_l (ZF.modelsKP Z) data.entry_supports).1.2 e b' b eb' eb
    subst b'
    have sameM := (fn0_function_l (ZF.modelsKP Z) data.domains).1.2 e m' m dm' dm
    subst m'
    exact ec_factor_unique_l Z.1 ff.2 fq fq' qb qb'
  case bound =>
    intro e q _ hq
    obtain_dep ⟨b, m, eb, dm, fb, fq, qb⟩ := hq
    exact (data.projection_space q).mpr ⟨m, (data.domains.bound_l dm).2, fn0_function_l (ZF.modelsKP Z) fq⟩
  refine ⟨PJ, ff, data.candidates, data.supports, data.lengths, data.parameters,
    data.row_spec, data.row_cover, data.entry_supports, data.entry_tests,
    data.entry_functions, fn0_of_function_l (ZF.modelsKP Z) fnPJ, ?_, ?_, ?_, data.base⟩
  · intro e b T h q eb eT eh eq
    obtain_dep ⟨b', m, eb', dm, fb, fq, qb⟩ := ((readPJ e q).mp eq).2
    have sameB := (fn0_function_l (ZF.modelsKP Z) data.entry_supports).1.2 e b' b eb' eb
    subst b'
    exact ⟨m, (data.domains.bound_l dm).2, fq, qb⟩
  · intro e T q m s t eT eq fq hs eval
    obtain_dep ⟨b, m', eb, dm', fb, fq', qb⟩ := ((readPJ e q).mp eq).2
    have sameM := fq'.domain_eq_l Z.1 fq
    have hm : M.mem m ω := sameM ▸ (data.domains.bound_l dm').2
    have support : Fn0_d m L b := sameM ▸ fb
    have comp : Cp0_d m ω L q f b := sameM ▸ qb
    have increasing : Jrp_increasing_d m b :=
      sameM ▸ data.entry_support_increasing e m' b dm' eb fb
    have fω := fn0_of_function_l (ZF.modelsKP Z) ff.1
    have tIncreasing : Jrp_increasing_d m t := by
      intro i j hi hj hij x y hix hjy
      obtain_dep ⟨qi, _, iqi⟩ := fq.2.1 i hi
      obtain_dep ⟨qj, _, jqj⟩ := fq.2.1 j hj
      obtain_dep ⟨bi, _, ibi⟩ := support.2.1 i hi
      obtain_dep ⟨bj, _, jbj⟩ := support.2.1 j hj
      have fbi := (comp.value_l fq fω iqi).mp ibi
      have fbj := (comp.value_l fq fω jqj).mp jbj
      have bi_bj := increasing i j hi hj hij bi bj ibi jbj
      exact data.candidates_preserve_support_order s hs qi qj bi bj x y fbi fbj bi_bj
        ((eval.value_l fq (data.candidates s hs) iqi).mp hix)
        ((eval.value_l fq (data.candidates s hs) jqj).mp hjy)
    exact (data.test_space e T eT t).mpr ⟨m, hm, eval.1, tIncreasing⟩
  · intro e b T h q eb eT eh eq
    exact data.entry_types e b T h eb eT eh

/-- 第 48 轮环境定理实际消费普通代表投影表。 -/
theoremₛ js_cover_countable_representative_projection_environments_l
    {ω c X R D E D₀ V L S C U A Len Params RowParams
      P PA PB PG Proj Dom f u : M.Domain}
    (data : Js_countable_representative_projection_data_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj Dom f u)
    (ff : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L)
    (hw : M.IsOmega ω) (environments : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) R ω) (power : M.IsPowerSetOf D₀ D) :
    ∃ PJ W Compat N Pool Number Pos Neg,
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) W R D ∧ Fn0_d W E Compat ∧
      Js_countable_formula_test_pool_d Z ω c X R D W E Compat D₀ N Pool Number Pos Neg ∧
      ∀ w fenv, Rd_entry_d w fenv Compat ↔
        ∃ r s, KPair_d M w r s ∧ M.mem r R ∧ M.mem s D ∧
          Jcf_environment_d (kp_pair_l (ZF.modelsKP Z)) ω V L X f s D A Len RowParams PA PB PG PJ u r fenv := by
  obtain_dep ⟨PJ, table⟩ := js_countable_representative_projection_table_l Z data ff
  obtain_dep ⟨W, Compat, N, Pool, Number, Pos, Neg, product, compatible, pool, readCompat⟩ :=
    js_cover_countable_formula_environments_l Z (c := c) table hw environments small power
  exact ⟨PJ, W, Compat, N, Pool, Number, Pos, Neg, product, compatible, pool, readCompat⟩

/-- 原文候选分支：每个实际查询和候选赋值都读出同一有限初段的环境。 -/
theoremₛ js_cover_countable_representative_projection_original_l
    {ω c X R D E D₀ V L S C U A Len Params RowParams
      P PA PB PG Proj Dom f u : M.Domain}
    (data : Js_countable_representative_projection_data_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj Dom f u)
    (ff : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L)
    (hw : M.IsOmega ω) (environments : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) R ω) (power : M.IsPowerSetOf D₀ D) :
    ∃ PJ W Compat N Pool Number Pos Neg,
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) W R D ∧ Fn0_d W E Compat ∧
      Js_countable_formula_test_pool_d Z ω c X R D W E Compat D₀ N Pool Number Pos Neg ∧
      (∀ w fenv, Rd_entry_d w fenv Compat ↔
        ∃ r s, KPair_d M w r s ∧ M.mem r R ∧ M.mem s D ∧
          Jcf_environment_d (kp_pair_l (ZF.modelsKP Z)) ω V L X f s D A Len RowParams PA PB PG PJ u r fenv) ∧
      ∀ p s, M.mem p Pool → M.mem s D →
        ∃ z r fenv n a Tpos Tneg, M.mem z N ∧ M.mem r R ∧ KPair_d M p z r ∧
          Jcf_candidate_env_d W Compat r s fenv ∧
          Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a z ∧ Rd_entry_d p Tpos Pos ∧ Rd_entry_d p Tneg Neg ∧
          (M.mem s Tpos ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a fenv) ∧
          (M.mem s Tneg ↔ ¬ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a fenv) ∧
          (∀ i x, Rd_entry_d i x fenv ↔ M.mem i ω ∧
            ((M.mem i n ∧ Jcf_parameter_value_d ω V L X f s D A Len RowParams
              PA PB PG PJ r n i x) ∨ (¬ M.mem i n ∧ x = u))) := by
  obtain_dep ⟨PJ, W, Compat, N, Pool, Number, Pos, Neg, product, compatible, pool, readCompat⟩ :=
    js_cover_countable_representative_projection_environments_l Z (c := c) data ff hw environments small power
  refine ⟨PJ, W, Compat, N, Pool, Number, Pos, Neg, product, compatible, pool, readCompat, ?_⟩
  intro p s hp hs
  exact js_countable_formula_test_pool_environment_original_l Z pool hw hp hs readCompat

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
