import YesMetaZFC.Model.SetTheory.Types.CanonicalSatisfaction
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition
import YesMetaZFC.SetTheory.Card.CountablePair
import Conjectures.YesMetaSetTheory.JensenSteelOriginalParameterFormulaTests.CoverCountableFormulaEnvironments

theorem Conjectures.YesMetaSetTheory.JensenSteelOriginalParameterFormulaTests :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let Fn := fun a b f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Fn0_d a b f
  let Comp := fun a b c f g h : M.Domain => YesMetaZFC.SetTheory.InnerModel.Cp0_d a b c f g h
  ∀ {ω c X R D E D₀ V L S C U A Len Params RowParams P PA PB PG Proj PJ f u : M.Domain},
  let Param := fun r s n i x : M.Domain =>
    ∃ a p e b T h q m t,
      Row r a A ∧ Row r n Len ∧ Row r p RowParams ∧ Row i e p ∧
      Row e b PA ∧ Row e T PB ∧ Row e h PG ∧ Row e q PJ ∧
      M.mem m ω ∧ Fn m ω q ∧ Comp m ω L q f b ∧ M.MemberSubset b a ∧
      M.mem s D ∧ Fn ω V s ∧ Comp m ω V q s t ∧ M.mem t T ∧ Row t x h
  ∀ (hw : M.IsOmega ω) (environments : M.IsFunctionSpace I E ω X)
    (small : M.CardinalLessOrEqual I R ω) (power : M.IsPowerSetOf D₀ D)
    (coordinates : M.IsSetInjectionFromTo I f ω L)
    (candidates : ∀ s, M.mem s D → Fn ω V s)
    (supports : Fn R S A) (lengths : Fn R ω Len) (parameters : Fn R Params RowParams)
    (rowSpec : ∀ r n p, Row r n Len → Row r p RowParams → Fn n P p)
    (rowCover : ∀ r a n p i e b, Row r a A → Row r n Len → Row r p RowParams →
      Row i e p → Row e b PA → M.MemberSubset b a)
    (entrySupports : Fn P S PA) (entryTests : Fn P C PB)
    (entryFunctions : Fn P U PG) (projections : Fn P Proj PJ)
    (entryProjection : ∀ e b T h q, Row e b PA → Row e T PB → Row e h PG → Row e q PJ →
      ∃ m, M.mem m ω ∧ Fn m ω q ∧ Comp m ω L q f b)
    (admissible : ∀ e T q m s t, Row e T PB → Row e q PJ → Fn m ω q → M.mem s D →
      Comp m ω V q s t → M.mem t T)
    (entryTypes : ∀ e b T h q, Row e b PA → Row e T PB → Row e h PG → Row e q PJ →
      ∃ Dom, Fn Dom X h ∧ M.MemberSubset T Dom)
    (base : M.mem u X),
∃ W Compat N Pool Number Pos Neg,
    M.IsCartesianProduct I W R D ∧ Fn W E Compat ∧
    M.IsCartesianProduct I Pool N R ∧ M.IsSetInjectionFromTo I Number Pool ω ∧
    ∀ p s, M.mem p Pool → M.mem s D →
      ∃ z r fenv n a Tpos Tneg, M.mem z N ∧ M.mem r R ∧ YesMetaZFC.SetTheory.KPair_d M p z r ∧
        (∃ w, M.mem w W ∧ YesMetaZFC.SetTheory.KPair_d M w r s ∧ Row w fenv Compat) ∧
        YesMetaZFC.SetTheory.Internal.Sc_num_d I ω a z ∧ Row p Tpos Pos ∧ Row p Tneg Neg ∧
        (M.mem s Tpos ↔ YesMetaZFC.SetTheory.Internal.Satisfies_d I ω c a fenv) ∧
        (M.mem s Tneg ↔ ¬ YesMetaZFC.SetTheory.Internal.Satisfies_d I ω c a fenv) ∧
        (∀ i x, Row i x fenv ↔ M.mem i ω ∧
          ((M.mem i n ∧ Param r s n i x) ∨ (¬ M.mem i n ∧ x = u))) := by
  intro M Z Kp I Row Fn Comp
  intro ω c X R D E D₀ V L S C U A Len Params RowParams P PA PB PG Proj PJ f u
  intro Param
  intro hw environments small power coordinates candidates supports lengths parameters rowSpec rowCover entrySupports entryTests entryFunctions projections entryProjection admissible entryTypes base
  have table : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_countable_formula_environment_table_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u :=
    ⟨coordinates, candidates, supports, lengths, parameters, rowSpec, rowCover, entrySupports,
      entryTests, entryFunctions, projections, entryProjection, admissible, entryTypes, base⟩
  obtain ⟨W, Compat, N, Pool, Number, Pos, Neg, product, compatible, pool, readCompat⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_countable_formula_environments_l Z (c := c) table hw environments small power
  refine ⟨W, Compat, N, Pool, Number, Pos, Neg, product, compatible, pool.product, pool.number, ?_⟩
  intro p s hp hs
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_countable_formula_test_pool_environment_original_l Z pool hw hp hs readCompat
