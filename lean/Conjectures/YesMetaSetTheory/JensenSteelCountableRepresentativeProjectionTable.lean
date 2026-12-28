import YesMetaZFC.SetTheory.Card.FiniteSequenceSyntax
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition
import Conjectures.YesMetaSetTheory.JensenSteelCountableRepresentativeProjectionTable.CoverCountableRepresentativeProjectionTable

theorem Conjectures.YesMetaSetTheory.JensenSteelCountableRepresentativeProjectionTable :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let Ordered := fun m t : M.Domain =>
  ∀ i j, M.mem i m → M.mem j m → M.mem i j →
    ∀ x y, Row i x t → Row j y t → M.mem x y
  ∀ {ω V L X R D S C U A Len Params RowParams P PA PB PG Proj Dom f u : M.Domain}
    (ff : M.IsSetInjectionFromTo I f ω L)
    (candidates : ∀ s, M.mem s D → YesMetaZFC.SetTheory.InnerModel.Fn0_d ω V s)
    (projection_space : YesMetaZFC.SetTheory.Fseq_space_d I ω ω Proj)
    (supports : YesMetaZFC.SetTheory.InnerModel.Fn0_d R S A)
    (lengths : YesMetaZFC.SetTheory.InnerModel.Fn0_d R ω Len)
    (parameters : YesMetaZFC.SetTheory.InnerModel.Fn0_d R Params RowParams)
    (row_spec : ∀ r n p, Row r n Len → Row r p RowParams →
    YesMetaZFC.SetTheory.InnerModel.Fn0_d n P p)
    (row_cover : ∀ r a n p i e b,
    Row r a A → Row r n Len → Row r p RowParams →
    Row i e p → Row e b PA → M.MemberSubset b a)
    (entry_supports : YesMetaZFC.SetTheory.InnerModel.Fn0_d P S PA)
    (entry_tests : YesMetaZFC.SetTheory.InnerModel.Fn0_d P C PB)
    (entry_functions : YesMetaZFC.SetTheory.InnerModel.Fn0_d P U PG)
    (domains : YesMetaZFC.SetTheory.InnerModel.Fn0_d P ω Dom)
    (entry_support_domain : ∀ e m b,
    Row e m Dom → Row e b PA → YesMetaZFC.SetTheory.InnerModel.Fn0_d m L b)
    (entry_support_cover : ∀ e m b,
    Row e m Dom → Row e b PA → YesMetaZFC.SetTheory.InnerModel.Fn0_d m L b →
    ∀ j x, Row j x b → ∃ k, Row k x f)
    (entry_support_increasing : ∀ e m b,
    Row e m Dom → Row e b PA → YesMetaZFC.SetTheory.InnerModel.Fn0_d m L b →
    Ordered m b)
    (candidates_preserve_support_order : ∀ s, M.mem s D →
    ∀ i j a b x y, Row i a f → Row j b f → M.mem a b →
      Row i x s → Row j y s → M.mem x y)
    (test_space : ∀ e T, Row e T PB → ∀ t,
    M.mem t T ↔ ∃ m, M.mem m ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d m V t ∧ Ordered m t)
    (entry_types : ∀ e b T h,
    Row e b PA → Row e T PB → Row e h PG →
    ∃ Dom', YesMetaZFC.SetTheory.InnerModel.Fn0_d Dom' X h ∧ M.MemberSubset T Dom')
    (base : M.mem u X),
∃ PJ, YesMetaZFC.SetTheory.InnerModel.Fn0_d P Proj PJ ∧
  (∀ p b T h q, Row p b PA → Row p T PB → Row p h PG → Row p q PJ →
    ∃ m, M.mem m ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d m ω q ∧ YesMetaZFC.SetTheory.InnerModel.Cp0_d m ω L q f b) ∧
  (∀ p T q m s t, Row p T PB → Row p q PJ → YesMetaZFC.SetTheory.InnerModel.Fn0_d m ω q → M.mem s D →
    YesMetaZFC.SetTheory.InnerModel.Cp0_d m ω V q s t → M.mem t T) := by
  intro M Z Kp I Row Ordered ω V L X R D S C U A Len Params RowParams P PA PB PG Proj Dom f u ff
  intro candidates projection_space supports lengths parameters row_spec row_cover entry_supports entry_tests entry_functions domains entry_support_domain entry_support_cover entry_support_increasing candidates_preserve_support_order test_space entry_types base
  let data : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_countable_representative_projection_data_d
    Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj Dom f u :=
    ⟨candidates, projection_space, supports, lengths, parameters, row_spec, row_cover, entry_supports, entry_tests, entry_functions, domains, entry_support_domain, entry_support_cover, entry_support_increasing, candidates_preserve_support_order, test_space, entry_types, base⟩
  obtain ⟨PJ, built⟩ := YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_countable_representative_projection_table_l Z data ff
  exact ⟨PJ, built.entry_projections, built.entry_projection, built.entry_admissible⟩
