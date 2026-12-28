import Conjectures.YesMetaSetTheory.JensenSteelCountableRepresentativeProjectionTable.CoverCountableRepresentativeProjectionTable

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Jrp_support_domain_d / jrp_support_domain_m
    (ω L S PA e n) in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ b ∈ S, rd_entry0_sat_l(e, b, PA) ∧ n ∈ ω ∧ Fn0_d(n, L, b)⟫

structure Js_countable_representative_support_data_d
    (ω V L X R D S C U A Len Params RowParams
      P PA PB PG Proj f u : M.Domain) : Prop where
  candidates : ∀ s, M.mem s D → Fn0_d ω V s
  projection_space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω ω Proj
  support_space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S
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
  entry_support_cover : ∀ e m b,
    Rd_entry_d e b PA → Fn0_d m L b →
    ∀ j x, Rd_entry_d j x b → ∃ k, Rd_entry_d k x f
  entry_support_increasing : ∀ e m b,
    Rd_entry_d e b PA → Fn0_d m L b →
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

theoremₛ js_countable_representative_support_domains_l
    {ω V L X R D S C U A Len Params RowParams
      P PA PB PG Proj f u : M.Domain}
    (data : Js_countable_representative_support_data_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj f u) :
    ∃ Dom, Fn0_d P ω Dom ∧
      (∀ e m b, Rd_entry_d e m Dom → Rd_entry_d e b PA →
        M.mem m ω ∧ Fn0_d m L b) ∧
      Js_countable_representative_projection_data_d
        Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj Dom f u := by
  classical
  obtainₛ Dom, fnDom, readDom := ⟪e ∈ P ↦ m ∈ ω |
    Jrp_support_domain_d(ω, L, S, PA, e, m)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro e he
    obtain_dep ⟨b, hb, eb⟩ := data.entry_supports.2.1 e he
    obtain_dep ⟨m, hm, fb⟩ := (data.support_space b).mp hb
    exact ⟨m, b, hb, eb, hm, fn0_of_function_l (ZF.modelsKP Z) fb⟩
  case unique =>
    intro e _ m m' hm hm'
    obtain_dep ⟨b, _, eb, _, fb⟩ := hm
    obtain_dep ⟨b', _, eb', _, fb'⟩ := hm'
    have sameB := (fn0_function_l (ZF.modelsKP Z) data.entry_supports).1.2 e b' b eb' eb
    subst b'
    exact (fb'.domain_eq_l Z.1 fb).symm
  case bound =>
    intro e m _ hm
    obtain_dep ⟨_, _, _, hm, _⟩ := hm
    exact hm
  have read {e m b : M.Domain} (em : Rd_entry_d e m Dom) (eb : Rd_entry_d e b PA) :
      M.mem m ω ∧ Fn0_d m L b := by
    obtain_dep ⟨b', _, eb', hm, fb'⟩ := ((readDom e m).mp em).2
    have sameB := (fn0_function_l (ZF.modelsKP Z) data.entry_supports).1.2 e b' b eb' eb
    subst b'
    exact ⟨hm, fb'⟩
  refine ⟨Dom, fn0_of_function_l (ZF.modelsKP Z) fnDom, ?_, ?_⟩
  · intro e m b em eb
    exact read em eb
  · refine ⟨data.candidates, data.projection_space, data.supports, data.lengths,
      data.parameters, data.row_spec, data.row_cover, data.entry_supports,
      data.entry_tests, data.entry_functions, fn0_of_function_l (ZF.modelsKP Z) fnDom, ?_,
      (fun e m b dm eb fb => data.entry_support_cover e m b eb fb),
      (fun e m b dm eb fb => data.entry_support_increasing e m b eb fb),
      data.candidates_preserve_support_order, data.test_space, data.entry_types,
      data.base⟩
    intro e m b em eb
    exact (read em eb).2

theoremₛ js_countable_representative_support_projection_table_l
    {ω V L X R D S C U A Len Params RowParams
      P PA PB PG Proj f u : M.Domain}
    (data : Js_countable_representative_support_data_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj f u)
    (ff : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L) :
    ∃ Dom PJ, Fn0_d P ω Dom ∧
      (∀ e m b, Rd_entry_d e m Dom → Rd_entry_d e b PA →
        M.mem m ω ∧ Fn0_d m L b) ∧
      Js_countable_formula_environment_table_d
        Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u := by
  obtain_dep ⟨Dom, fnDom, readDom, projectionData⟩ :=
    js_countable_representative_support_domains_l Z data
  obtain_dep ⟨PJ, table⟩ :=
    js_countable_representative_projection_table_l Z projectionData ff
  exact ⟨Dom, PJ, fnDom, readDom, table⟩

theoremₛ js_countable_representative_support_projection_environments_l
    {ω c X R D E D₀ V L S C U A Len Params RowParams
      P PA PB PG Proj f u : M.Domain}
    (data : Js_countable_representative_support_data_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj f u)
    (ff : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L)
    (hw : M.IsOmega ω) (environments : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) R ω) (power : M.IsPowerSetOf D₀ D) :
    ∃ Dom PJ W Compat N Pool Number Pos Neg,
      Fn0_d P ω Dom ∧
      (∀ e m b, Rd_entry_d e m Dom → Rd_entry_d e b PA →
        M.mem m ω ∧ Fn0_d m L b) ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) W R D ∧ Fn0_d W E Compat ∧
      Js_countable_formula_test_pool_d Z ω c X R D W E Compat D₀ N Pool Number Pos Neg ∧
      ∀ w fenv, Rd_entry_d w fenv Compat ↔
        ∃ r s, KPair_d M w r s ∧ M.mem r R ∧ M.mem s D ∧
          Jcf_environment_d (kp_pair_l (ZF.modelsKP Z)) ω V L X f s D A Len RowParams PA PB PG PJ u r fenv := by
  obtain_dep ⟨Dom, fnDom, readDom, projectionData⟩ :=
    js_countable_representative_support_domains_l Z data
  obtain_dep ⟨PJ, W, Compat, N, Pool, Number, Pos, Neg, product, compatible, pool, readCompat⟩ :=
    js_cover_countable_representative_projection_environments_l Z
      (c := c) projectionData ff hw environments small power
  exact ⟨Dom, PJ, W, Compat, N, Pool, Number, Pos, Neg, fnDom, readDom,
    product, compatible, pool, readCompat⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
