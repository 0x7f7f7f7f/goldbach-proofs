import Conjectures.YesMetaSetTheory.JensenSteelOriginalParameterFormulaTests.CoverCountableFormulaTestPool
import YesMetaZFC.Model.SetTheory.Internal.Theory
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate_rule jcf_entry := rd_entry0_sat_l
set_predicate_rule jcf_comp := cp0_sat_l

structure Js_countable_formula_environment_table_d
    (ω V L X R D S C U A Len Params RowParams
      P PA PB PG Proj PJ f u : M.Domain) : Prop where
  coordinates : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L
  candidates : ∀ s, M.mem s D → Fn0_d ω V s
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
  entry_projections : Fn0_d P Proj PJ
  entry_projection : ∀ p b T h q,
    Rd_entry_d p b PA → Rd_entry_d p T PB → Rd_entry_d p h PG →
    Rd_entry_d p q PJ → ∃ m, M.mem m ω ∧ Fn0_d m ω q ∧ Cp0_d m ω L q f b
  entry_admissible : ∀ p T q m s t,
    Rd_entry_d p T PB → Rd_entry_d p q PJ → Fn0_d m ω q → M.mem s D →
    Cp0_d m ω V q s t → M.mem t T
  entry_types : ∀ p b T h q,
    Rd_entry_d p b PA → Rd_entry_d p T PB → Rd_entry_d p h PG →
    Rd_entry_d p q PJ → ∃ Dom, Fn0_d Dom X h ∧ M.MemberSubset T Dom
  base : M.mem u X

set_predicate Jcf_parameter_value_d / jcf_parameter_value_m
    (ω V L X f s D A Len RowParams PA PB PG PJ r n i x) in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ a p e b T h q m t,
    jcf_entry(r, a, A) ∧ jcf_entry(r, n, Len) ∧ jcf_entry(r, p, RowParams) ∧
    jcf_entry(i, e, p) ∧ jcf_entry(e, b, PA) ∧ jcf_entry(e, T, PB) ∧
    jcf_entry(e, h, PG) ∧ jcf_entry(e, q, PJ) ∧
    m ∈ ω ∧ Fn0_d(m, ω, q) ∧ jcf_comp(m, ω, L, q, f, b) ∧
    (∀ x ∈ b, x ∈ a) ∧
    s ∈ D ∧ Fn0_d(ω, V, s) ∧
    jcf_comp(m, ω, V, q, s, t) ∧ t ∈ T ∧ jcf_entry(t, x, h)⟫

set_predicate Jcf_finite_assignment_d / jcf_finite_assignment_m
    (ω V L X f s D A Len RowParams PA PB PG PJ r n v) in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪jcf_entry(r, n, Len) ∧ Fn0_d(n, X, v) ∧
    ∀ i ∈ n, ∀ x, jcf_entry(i, x, v) ↔
      Jcf_parameter_value_d(ω, V, L, X, f, s, D, A, Len, RowParams, PA, PB, PG, PJ, r, n, i, x)⟫

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Jcf_environment_d / jcf_environment_m
    (ω V L X f s D A Len RowParams PA PB PG PJ u r fenv) in M using J :=
  ⟪∃ n v, Jcf_finite_assignment_d(ω, V, L, X, f, s, D, A, Len, RowParams, PA, PB, PG, PJ, r, n, v) ∧
    senv_fill_sat_l(ω, u, n, v, fenv)⟫

set_predicate Jcf_table_environment_d / jcf_table_environment_m
    (ω V L X f D A Len RowParams PA PB PG PJ u R w fenv) in M using J :=
  ⟪∃ r s, kpair0_sat_l(w, r, s) ∧ r ∈ R ∧ s ∈ D ∧
    Jcf_environment_d(ω, V, L, X, f, s, D, A, Len, RowParams, PA, PB, PG, PJ, u, r, fenv)⟫

end

include Z in
theoremₛ jcf_parameter_value_unique_l
    {ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u r s n i x y : M.Domain}
    (table : Js_countable_formula_environment_table_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (hx : Jcf_parameter_value_d ω V L X f s D A Len RowParams PA PB PG PJ r n i x)
    (hy : Jcf_parameter_value_d ω V L X f s D A Len RowParams PA PB PG PJ r n i y) : x = y := by
  obtain_dep ⟨a, p, e, b, T, h, q, m, t, ra, rn, rp, ie, eb, eT, eh, eq, hm, fq, qb, subBA, hs, fs, eval, htT, hx⟩ := hx
  obtain_dep ⟨a', p', e', b', T', h', q', m', t', ra', rn', rp', ie', eb', eT', eh', eq', _, fq', _, _, hs', fs', eval', htT', hy⟩ := hy
  have sameA := (fn0_function_l (ZF.modelsKP Z) table.supports).1.2 r a' a ra' ra
  subst a'
  have hp := table.row_spec r n p rn rp
  have sameP := (fn0_function_l (ZF.modelsKP Z) table.parameters).1.2 r p' p rp' rp
  subst p'
  have sameE := (fn0_function_l (ZF.modelsKP Z) hp).1.2 i e' e ie' ie
  subst e'
  have sameB := (fn0_function_l (ZF.modelsKP Z) table.entry_supports).1.2 e b' b eb' eb
  subst b'
  have sameT := (fn0_function_l (ZF.modelsKP Z) table.entry_tests).1.2 e T' T eT' eT
  subst T'
  have sameH := (fn0_function_l (ZF.modelsKP Z) table.entry_functions).1.2 e h' h eh' eh
  subst h'
  have sameQ := (fn0_function_l (ZF.modelsKP Z) table.entry_projections).1.2 e q' q eq' eq
  subst q'
  have sameDomain := Z.1.eq_of_same_members m' m fun j =>
    ((fn0_function_l (ZF.modelsKP Z) fq').2.1 j).trans ((fn0_function_l (ZF.modelsKP Z) fq).2.1 j).symm
  subst m'
  have sameValue := cp0_unique_l Z.1 fq fs eval eval'
  subst t'
  obtain_dep ⟨Dom, fh, sub⟩ := table.entry_types e b T h q eb eT eh eq
  exact (fn0_function_l (ZF.modelsKP Z) fh).1.2 t x y hx hy

include Z in
theoremₛ jcf_parameter_value_bound_l
    {ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u r s n i x : M.Domain}
    (table : Js_countable_formula_environment_table_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (hx : Jcf_parameter_value_d ω V L X f s D A Len RowParams PA PB PG PJ r n i x) :
    M.mem x X := by
  obtain_dep ⟨a, p, e, b, T, h, q, m, t, ra, rn, rp, ie, eb, eT, eh, eq, hm, fq, qb, subBA, hs, fs, eval, htT, hx⟩ := hx
  obtain_dep ⟨Dom, fh, sub⟩ := table.entry_types e b T h q eb eT eh eq
  exact (fh.bound_l hx).2

include Z in
theoremₛ jcf_finite_assignment_exists_l
    {ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u r s : M.Domain}
    (table : Js_countable_formula_environment_table_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (hr : M.mem r R) (hs : M.mem s D) :
    ∃ n v, Jcf_finite_assignment_d ω V L X f s D A Len RowParams PA PB PG PJ r n v := by
  obtain_dep ⟨n, _, rn⟩ := table.lengths.2.1 r hr
  obtain_dep ⟨p, _, rp⟩ := table.parameters.2.1 r hr
  obtain_dep ⟨a, _, ra⟩ := table.supports.2.1 r hr
  have hp := table.row_spec r n p rn rp
  have fs := table.candidates s hs
  obtainₛ v, fn, read := ⟪i ∈ n ↦ x ∈ X |
    Jcf_parameter_value_d(ω, V, L, X, f, s, D, A, Len, RowParams, PA, PB, PG, PJ, r, n, i, x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨e, _, ie⟩ := hp.2.1 i hi
    obtain_dep ⟨b, _, eb⟩ := table.entry_supports.2.1 e (hp.bound_l ie).2
    obtain_dep ⟨T, _, eT⟩ := table.entry_tests.2.1 e (hp.bound_l ie).2
    obtain_dep ⟨h, _, eh⟩ := table.entry_functions.2.1 e (hp.bound_l ie).2
    obtain_dep ⟨q, _, eq⟩ := table.entry_projections.2.1 e (hp.bound_l ie).2
    obtain_dep ⟨m, hm, fq, qb⟩ := table.entry_projection e b T h q eb eT eh eq
    have subBA := table.row_cover r a n p i e b ra rn rp ie eb
    obtain_dep ⟨t, eval⟩ := cp0_exists_l (ZF.modelsKP Z) fq fs
    have htT := table.entry_admissible e T q m s t eT eq fq hs eval
    obtain_dep ⟨Dom, fh, sub⟩ := table.entry_types e b T h q eb eT eh eq
    obtain_dep ⟨x, _, hx⟩ := fh.2.1 t (sub t htT)
    exact ⟨x, a, p, e, b, T, h, q, m, t, ra, rn, rp, ie, eb, eT, eh, eq, hm, fq, qb,
      (fun y hy => subBA y hy), hs, fs, eval, htT, hx⟩
  case unique =>
    intro i _ x y hx hy
    exact jcf_parameter_value_unique_l Z table hx hy
  case bound =>
    intro i x _ hx
    exact jcf_parameter_value_bound_l Z table hx
  refine ⟨n, v, rn, fn0_of_function_l (ZF.modelsKP Z) fn, ?_⟩
  intro i hi x
  exact (read i x).trans (and_iff_right hi)

include Z in
theoremₛ jcf_finite_assignment_unique_l
    {ω V L X D A Len RowParams PA PB PG PJ f r s n v w : M.Domain}
    (hv : Jcf_finite_assignment_d ω V L X f s D A Len RowParams PA PB PG PJ r n v)
    (hw : Jcf_finite_assignment_d ω V L X f s D A Len RowParams PA PB PG PJ r n w) : v = w := by
  obtain_dep ⟨rn, fv, readV⟩ := hv
  obtain_dep ⟨rn', fw, readW⟩ := hw
  apply fv.ext_l Z.1 fw
  intro i hi
  obtain_dep ⟨x, _, hx⟩ := fv.2.1 i hi
  exact ⟨x, hx, (readW i hi x).mpr ((readV i hi x).mp hx)⟩

include Z in
theoremₛ jcf_environment_exists_l
    {ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u r s : M.Domain}
    (table : Js_countable_formula_environment_table_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (hr : M.mem r R) (hs : M.mem s D) :
    ∃ fenv, Jcf_environment_d (kp_pair_l (ZF.modelsKP Z)) ω V L X f s D A Len RowParams PA PB PG PJ u r fenv ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) fenv ω X := by
  obtain_dep ⟨n, v, hfinite⟩ := jcf_finite_assignment_exists_l Z table hr hs
  obtain_dep ⟨fenv, hfill, hfenv⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω)
    (fn0_function_l (ZF.modelsKP Z) hfinite.2.1) table.base
  exact ⟨fenv, ⟨n, v, hfinite, hfill⟩, hfenv⟩

include Z in
theoremₛ jcf_environment_function_l
    {ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u r s fenv : M.Domain}
    (table : Js_countable_formula_environment_table_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (h : Jcf_environment_d (kp_pair_l (ZF.modelsKP Z)) ω V L X f s D A Len RowParams PA PB PG PJ u r fenv) :
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) fenv ω X := by
  obtain_dep ⟨n, v, hfinite, hfill⟩ := h
  obtain_dep ⟨rn, fn, read⟩ := hfinite
  exact Senv_fill_d.function_l (kp_pair_l (ZF.modelsKP Z)) hfill (fn0_function_l (ZF.modelsKP Z) fn) table.base

include Z in
theoremₛ jcf_environment_unique_l
    {ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u r s fenv genv : M.Domain}
    (table : Js_countable_formula_environment_table_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (hf : Jcf_environment_d (kp_pair_l (ZF.modelsKP Z)) ω V L X f s D A Len RowParams PA PB PG PJ u r fenv)
    (hg : Jcf_environment_d (kp_pair_l (ZF.modelsKP Z)) ω V L X f s D A Len RowParams PA PB PG PJ u r genv) : fenv = genv := by
  obtain_dep ⟨n, v, hv, hfill⟩ := hf
  obtain_dep ⟨m, w, hw, hgfill⟩ := hg
  have rn := hv.1
  have rm := hw.1
  have same := (fn0_function_l (ZF.modelsKP Z) table.lengths).1.2 r m n rm rn
  subst m
  have sameV := jcf_finite_assignment_unique_l Z hv hw
  subst w
  exact senv_fill_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hfill hgfill

include Z in
theoremₛ jcf_finite_fill_original_l
    {ω V L X f s D A Len RowParams PA PB PG PJ u r n v fenv i x : M.Domain}
    (hfinite : Jcf_finite_assignment_d ω V L X f s D A Len RowParams PA PB PG PJ r n v)
    (hfill : Senv_fill_d (kp_pair_l (ZF.modelsKP Z)) ω u n v fenv) :
    Rd_entry_d i x fenv ↔ M.mem i ω ∧
      ((M.mem i n ∧ Jcf_parameter_value_d ω V L X f s D A Len RowParams PA PB PG PJ r n i x) ∨
        (¬ M.mem i n ∧ x = u)) := by
  obtain_dep ⟨rn, fn, read⟩ := hfinite
  constructor
  · intro hx
    obtain_dep ⟨hi, h⟩ := (hfill.2 i x).mp hx
    refine ⟨hi, ?_⟩
    rcases h with ⟨hin, hix⟩ | ⟨hn, rfl⟩
    · exact Or.inl ⟨hin, (read i hin x).mp hix⟩
    · exact Or.inr ⟨hn, rfl⟩
  · rintro ⟨hi, h⟩
    apply (hfill.2 i x).mpr
    refine ⟨hi, ?_⟩
    rcases h with ⟨hin, value⟩ | ⟨hn, rfl⟩
    · exact Or.inl ⟨hin, (read i hin x).mpr value⟩
    · exact Or.inr ⟨hn, rfl⟩

theoremₛ js_cover_countable_formula_environments_l
    {ω c X R D E D₀ V L S C U A Len Params RowParams
      P PA PB PG Proj PJ f u : M.Domain}
    (table : Js_countable_formula_environment_table_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (hw : M.IsOmega ω) (environments : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) R ω) (power : M.IsPowerSetOf D₀ D) :
    ∃ W Compat N Pool Number Pos Neg,
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) W R D ∧ Fn0_d W E Compat ∧
      Js_countable_formula_test_pool_d Z ω c X R D W E Compat D₀ N Pool Number Pos Neg ∧
      ∀ w fenv, Rd_entry_d w fenv Compat ↔
        ∃ r s, KPair_d M w r s ∧ M.mem r R ∧ M.mem s D ∧
          Jcf_environment_d (kp_pair_l (ZF.modelsKP Z)) ω V L X f s D A Len RowParams PA PB PG PJ u r fenv := by
  obtainₛ W, product := ⟪R × D⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ Compat, fnCompat, readCompat := ⟪w ∈ W ↦ fenv ∈ E |
    Jcf_table_environment_d(ω, V, L, X, f, D, A, Len, RowParams, PA, PB, PG, PJ, u, R, w, fenv)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro w hwW
    obtain_dep ⟨r, hr, s, hs, pair⟩ := (product w).mp hwW
    obtain_dep ⟨fenv, env, _⟩ := jcf_environment_exists_l Z table hr hs
    exact ⟨fenv, r, s, pair, hr, hs, env⟩
  case unique =>
    intro w _ fenv genv hf hg
    obtain_dep ⟨r, s, pair, hr, hs, env⟩ := hf
    obtain_dep ⟨r', s', pair', hr', hs', env'⟩ := hg
    obtain_dep ⟨rfl, rfl⟩ := kpair_injective_l M pair' pair
    exact jcf_environment_unique_l Z table env env'
  case bound =>
    intro w fenv _ h
    obtain_dep ⟨r, s, pair, hr, hs, env⟩ := h
    exact (environments fenv).mpr (jcf_environment_function_l Z table env)
  have compatible : Fn0_d W E Compat := fn0_of_function_l (ZF.modelsKP Z) fnCompat
  obtain_dep ⟨N, Pool, Number, Pos, Neg, pool⟩ :=
    js_cover_countable_formula_test_pool_l Z (c := c) hw product compatible environments small power
  refine ⟨W, Compat, N, Pool, Number, Pos, Neg, product, compatible, pool, ?_⟩
  intro w fenv
  constructor
  · intro edge
    have tableEnv := ((readCompat w fenv).mp edge).2
    obtain_dep ⟨r, s, pair, hr, hs, env⟩ := tableEnv
    exact ⟨r, s, pair, hr, hs, env⟩
  · rintro ⟨r, s, pair, hr, hs, env⟩
    apply (readCompat w fenv).mpr
    exact ⟨(product w).mpr ⟨r, hr, s, hs, pair⟩, r, s, pair, hr, hs, env⟩

theoremₛ js_countable_formula_test_pool_environment_original_l
    {ω c X R D W E Compat D₀ N Pool Number Pos Neg p s
      V L A Len RowParams PA PB PG PJ f u : M.Domain}
    (pool : Js_countable_formula_test_pool_d Z ω c X R D W E Compat D₀ N Pool Number Pos Neg)
    (hw : M.IsOmega ω) (hp : M.mem p Pool) (hs : M.mem s D)
    (readCompat : ∀ w fenv, Rd_entry_d w fenv Compat ↔
      ∃ r s, KPair_d M w r s ∧ M.mem r R ∧ M.mem s D ∧
        Jcf_environment_d (kp_pair_l (ZF.modelsKP Z)) ω V L X f s D A Len RowParams PA PB PG PJ u r fenv) :
    ∃ z r fenv n a Tpos Tneg, M.mem z N ∧ M.mem r R ∧ KPair_d M p z r ∧
      Jcf_candidate_env_d W Compat r s fenv ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a z ∧ Rd_entry_d p Tpos Pos ∧ Rd_entry_d p Tneg Neg ∧
      (M.mem s Tpos ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a fenv) ∧
      (M.mem s Tneg ↔ ¬ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a fenv) ∧
      (∀ i x, Rd_entry_d i x fenv ↔ M.mem i ω ∧
        ((M.mem i n ∧ Jcf_parameter_value_d ω V L X f s D A Len RowParams PA PB PG PJ r n i x) ∨
          (¬ M.mem i n ∧ x = u))) := by
  obtain_dep ⟨z, r, fenv, a, Tpos, Tneg, hz, hr, _, pair, env, code, _, posRow, negRow,
    _, _, posSat, negSat, _, _⟩ :=
    js_countable_formula_test_pool_candidate_l Z pool hw hp hs
  obtain_dep ⟨w, hw, pairW, edge⟩ := env
  obtain_dep ⟨r', s', pairW', hr', hs', tableEnv⟩ := (readCompat w fenv).mp edge
  obtain_dep ⟨sameR, sameS⟩ := kpair_injective_l M pairW' pairW
  subst r'
  subst s'
  obtain_dep ⟨n, v, hfinite, hfill⟩ := tableEnv
  exact ⟨z, r, fenv, n, a, Tpos, Tneg, hz, hr, pair, ⟨w, hw, pairW, edge⟩, code,
    posRow, negRow, posSat, negSat, fun _ _ => jcf_finite_fill_original_l Z hfinite hfill⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
