import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverCountableBadTreeClosedSupportRealization
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverCountableBadTreeQueryAssignment

/-! # §5.22 闭支撑纤维上的原查询槽值与限制一致

第 68 轮留下两条互相独立的结果：闭支撑共同纤维给出实际的共同坐标列 `f : ω ↪ L` 与共同
纤维 `g : ω → κ`；源内赋值给出由原代表投影行读回的槽值。本模块把二者接到同一批原行上：

* `jbcf_eval_shared_output_l` 与 `jbcf_eval_nested_output_l` 给出 `Ec_eval_d` 的具体限制
  一致：同一支撑元素经共同坐标列和共同纤维求值时两侧输出相等；条目支撑 `b ⊆ a` 时，
  行支撑求值与条目支撑求值在条目支撑的每个坐标上相等；
* `js_cover_countable_bad_tree_slot_values_l` 由
  `js_cover_countable_bad_tree_source_assignment_l` 的源内赋值读回原槽值与原参数值，
  `js_cover_countable_bad_tree_original_test_point_l` 把原参数值解码成原条目行与原测试点；
* `js_cover_countable_bad_tree_fiber_projection_agreement_l` 把限制一致放到原有限投影
  `q : m → ω` 上逐坐标陈述；
* `js_cover_countable_bad_tree_closed_fiber_original_query_l` 同时消费两条输入定理，只用
  原长度行、原支撑行与原条目行给出槽值、解码的原测试点以及闭支撑纤维的限制一致。

本模块不假设新的共同候选，不引入任意约定的映射，也不再使用原样的 `queryRead`。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- 同一支撑元素经共同坐标列和共同纤维求值时，两侧输出相等。 -/
theoremₛ jbcf_eval_shared_output_l
    {ω κ L f g a b r₀ r₁ j l x u v : M.Domain}
    (ff : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L) (fg : Fn0_d ω κ g)
    (hax : Rd_entry_d j x a) (hbx : Rd_entry_d l x b)
    (hr₀ : Ec_eval_d ω κ L f g a r₀) (hr₁ : Ec_eval_d ω κ L f g b r₁)
    (hru : Rd_entry_d j u r₀) (hrv : Rd_entry_d l v r₁) : u = v := by
  obtain_dep ⟨m, q, hq, hqa, hqr⟩ := hr₀
  obtain_dep ⟨n, t, ht, htb, hts⟩ := hr₁
  have fFn : Fn0_d ω L f := fn0_of_function_l (ZF.modelsKP Z) ff.1
  obtain_dep ⟨p, hjp, hpx⟩ := (hqa.entry_l hq fFn).mp hax
  obtain_dep ⟨p', hlp', hp'x⟩ := (htb.entry_l ht fFn).mp hbx
  have same : p = p' := ff.2 p p' x hpx hp'x
  subst p'
  obtain_dep ⟨p₀, hjp₀, hpu⟩ := (hqr.entry_l hq fg).mp hru
  obtain_dep ⟨p₁, hlp₁, hp₁v⟩ := (hts.entry_l ht fg).mp hrv
  have left : p = p₀ := (fn0_function_l (ZF.modelsKP Z) hq).1.2 j p p₀ hjp hjp₀
  have right : p = p₁ := (fn0_function_l (ZF.modelsKP Z) ht).1.2 l p p₁ hlp' hlp₁
  subst p₀ p₁
  exact (fn0_function_l (ZF.modelsKP Z) fg).1.2 p u v hpu hp₁v

include Z in
/-- 嵌套支撑：条目支撑的每个坐标同时是行支撑的坐标，故行支撑求值与条目支撑求值在该
    坐标上给出同一纤维值。 -/
theoremₛ jbcf_eval_nested_output_l
    {ω κ L f g a b r₀ r₁ l x u v : M.Domain}
    (ff : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L) (fg : Fn0_d ω κ g)
    (sub : M.MemberSubset b a)
    (hr₀ : Ec_eval_d ω κ L f g a r₀) (hr₁ : Ec_eval_d ω κ L f g b r₁)
    (hbx : Rd_entry_d l x b) (hru : Rd_entry_d l u r₀) (hrv : Rd_entry_d l v r₁) : u = v := by
  have hax : Rd_entry_d l x a := jbqa_pair_member_mono_l Z sub hbx
  exact jbcf_eval_shared_output_l Z ff fg hax hbx hr₀ hr₁ hru hrv

include Z in
/-- 闭支撑纤维在原有限投影上逐坐标一致：原投影 `q : m → ω` 的每个坐标上，行支撑求值
    与条目支撑求值给出同一纤维值。 -/
theoremₛ js_cover_countable_bad_tree_fiber_projection_agreement_l
    {ω κ L f g a b ρ₀ ρ₁ m q f₀ : M.Domain}
    (ff : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L) (fg : Fn0_d ω κ g)
    (sub : M.MemberSubset b a)
    (hr₀ : Ec_eval_d ω κ L f g a ρ₀) (hr₁ : Ec_eval_d ω κ L f g b ρ₁)
    (qb : Cp0_d m ω L q f₀ b) :
    ∀ i, M.mem i m → ∃ x, Rd_entry_d i x b ∧
      ∀ y w, Rd_entry_d i y ρ₀ → Rd_entry_d i w ρ₁ → y = w := by
  intro i hi
  obtain_dep ⟨_, _, x, _, _, _, hix⟩ := qb.2 i hi
  have hax : Rd_entry_d i x a := jbqa_pair_member_mono_l Z sub hix
  exact ⟨x, hix, fun y w hy hw => jbcf_eval_shared_output_l Z ff fg hax hix hr₀ hr₁ hy hw⟩

include Z in
/-- 原参数值解码出原条目行与原测试点：槽值 `x` 是原条目函数 `h` 在原测试点 `t ∈ T` 上的值，
    而 `t` 是原候选 `s` 沿原投影 `q` 的像。 -/
theoremₛ js_cover_countable_bad_tree_original_test_point_l
    {ω V L X f s D A Len RowParams PA PB PG PJ r n i x : M.Domain}
    (value : Jcf_parameter_value_d ω V L X f s D A Len RowParams PA PB PG PJ r n i x) :
    ∃ a p e b T h q m t, Rd_entry_d r a A ∧ Rd_entry_d r n Len ∧ Rd_entry_d r p RowParams ∧
      Rd_entry_d i e p ∧ Rd_entry_d e b PA ∧ Rd_entry_d e T PB ∧ Rd_entry_d e h PG ∧
      Rd_entry_d e q PJ ∧ M.mem m ω ∧ Fn0_d m ω q ∧ Cp0_d m ω L q f b ∧ M.MemberSubset b a ∧
      M.mem s D ∧ Fn0_d ω V s ∧ Cp0_d m ω V q s t ∧ M.mem t T ∧ Rd_entry_d t x h := by
  obtain_dep ⟨a, p, e, b, T, h, q, m, t, ra, rn, rp, ie, eb, eT, eh, eq, hm, fq, qb,
    subBA, hs, fs, eval, htT, hx⟩ := value
  exact ⟨a, p, e, b, T, h, q, m, t, ra, rn, rp, ie, eb, eT, eh, eq, hm, fq, qb,
    subBA, hs, fs, eval, htT, hx⟩

include Z in
/-- 由源内赋值读回原槽值：原长度行、原行参数行与原条目行决定槽 `i` 上的原参数值。 -/
theoremₛ js_cover_countable_bad_tree_slot_values_l
    {ω c V L X R D Q S C U A Len Params RowParams P PA PB PG Proj PJ f u r E W Compat
      n p i e v a : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R) (hDX : M.mem D X)
    (hωX : M.mem ω X) (hVX : M.mem V X)
    (table : Js_countable_formula_environment_table_d
      Z ω V L X Q D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (hr : M.mem r Q) (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X)
    (compatible : Fn0_d W E Compat)
    (candidateTotal : ∀ v', M.mem v' D →
      ∃ a', M.mem a' E ∧ Jcf_candidate_env_d W Compat r v' a')
    (readCompat : ∀ w a', Rd_entry_d w a' Compat ↔
      ∃ r' v', KPair_d M w r' v' ∧ M.mem r' Q ∧ M.mem v' D ∧
        Jcf_environment_d (kp_pair_l (ZF.modelsKP Z)) ω V L X f v' D A Len RowParams PA PB PG PJ u r' a')
    (rowMembers : ∀ e' h q, Rd_entry_d e' h PG → Rd_entry_d e' q PJ → M.mem h X ∧ M.mem q X)
    (rn : Rd_entry_d r n Len) (rp : Rd_entry_d r p RowParams) (ie : Rd_entry_d i e p)
    (hv : M.mem v D) (candidate : Jcf_candidate_env_d W Compat r v a) :
    ∃ env g x, M.mem env E ∧ Pe_repr_d (kp_pair_l (ZF.modelsKP Z)) ω D X R env ∧
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) i g env ∧ Rf_fun_d (kp_pair_l (ZF.modelsKP Z)) X R D g ∧ Rf_val_d (kp_pair_l (ZF.modelsKP Z)) X R v x g ∧
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) i x a ∧ M.mem i ω ∧
      Jcf_parameter_value_d ω V L X f v D A Len RowParams PA PB PG PJ r n i x := by
  obtain_dep ⟨env, henv, repr, candidateAssign⟩ :=
    js_cover_countable_bad_tree_source_assignment_l Z hω hX hm theory hDX hωX hVX table hr hE
      compatible candidateTotal readCompat rowMembers
  have hp := table.row_spec r n p rn rp
  have hin : M.mem i n := (hp.bound_l ie).1
  have hnω : M.mem n ω := (table.lengths.bound_l rn).2
  have hiω : M.mem i ω := hω.transitive (ZF.modelsKP Z) n hnω i hin
  obtain_dep ⟨g, x, ig, hfun, hval, ix⟩ := candidateAssign v a hv candidate i hiω
  obtain_dep ⟨m, rm, read⟩ := js_cover_countable_bad_tree_query_row_l Z readCompat candidate
  have same : m = n := (fn0_function_l (ZF.modelsKP Z) table.lengths).1.2 r m n rm rn
  subst m
  obtain_dep ⟨_, raw | outside⟩ := (read i x).mp ix
  · exact ⟨env, g, x, henv, repr, ig, hfun, hval, ix, hiω, raw.2⟩
  · exact (outside.1 hin).elim

include Z in
/-- 同时消费闭支撑共同纤维与源内赋值：原行 `r` 的原槽 `i` 上，槽值由原参数值读回并解码出
    原测试点；同一原条目支撑与原行支撑由同一闭支撑纤维实现，两者在原有限投影上逐坐标
    一致，共同支撑元素在共同坐标列中只有一个纤维坐标。 -/
theoremₛ js_cover_countable_bad_tree_closed_fiber_original_query_l
    {ω κ K V R δ L F W₀ S C : M.Domain}
    {c X R' D Q U A Len Params RowParams P PA PB PG Proj PJ f₀ u V₀ : M.Domain}
    {a b T e p n i r E W Compat v a' : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K V R)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V) (limit : M.IsLimitOrdinal δ)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω V R κ L F)
    (hW : M.mem W₀ V) (power : FilterZF.Source_d V K W₀)
    (seq : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S)
    (hX : M.TransitiveSet X) (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R')
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R') (hDX : M.mem D X)
    (hωX : M.mem ω X) (hV₀X : M.mem V₀ X)
    (table : Js_countable_formula_environment_table_d
      Z ω V₀ L X Q D S C U A Len Params RowParams P PA PB PG Proj PJ f₀ u)
    (hr : M.mem r Q) (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X)
    (compatible : Fn0_d W E Compat)
    (candidateTotal : ∀ v', M.mem v' D →
      ∃ c', M.mem c' E ∧ Jcf_candidate_env_d W Compat r v' c')
    (readCompat : ∀ w c', Rd_entry_d w c' Compat ↔
      ∃ r' v', KPair_d M w r' v' ∧ M.mem r' Q ∧ M.mem v' D ∧
        Jcf_environment_d (kp_pair_l (ZF.modelsKP Z)) ω V₀ L X f₀ v' D A Len RowParams PA PB PG PJ u r' c')
    (rowMembers : ∀ e' h q, Rd_entry_d e' h PG → Rd_entry_d e' q PJ → M.mem h X ∧ M.mem q X)
    (ra : Rd_entry_d r a A) (rn : Rd_entry_d r n Len) (rp : Rd_entry_d r p RowParams)
    (ie : Rd_entry_d i e p) (eb : Rd_entry_d e b PA) (eT : Rd_entry_d e T PB)
    (largeRow : ∀ U, Rd_entry_d a U F → M.mem T U)
    (largeEntry : ∀ U, Rd_entry_d b U F → M.mem T U)
    (hv : M.mem v D) (candidate : Jcf_candidate_env_d W Compat r v a') :
    ∃ f g env x h q m t, M.mem f V ∧ M.mem g V ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L ∧ Fn0_d ω κ g ∧
      M.mem env E ∧ Pe_repr_d (kp_pair_l (ZF.modelsKP Z)) ω D X R' env ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) i x a' ∧ M.mem x X ∧
      Jcf_parameter_value_d ω V₀ L X f₀ v D A Len RowParams PA PB PG PJ r n i x ∧
      Rd_entry_d e h PG ∧ Rd_entry_d e q PJ ∧ M.mem m ω ∧ Fn0_d m ω q ∧ Cp0_d m ω L q f₀ b ∧
      Cp0_d m ω V₀ q v t ∧ M.mem t T ∧ Rd_entry_d t x h ∧
      ∃ ρ₀ ρ₁, M.mem ρ₀ T ∧ M.mem ρ₁ T ∧ Ec_eval_d ω κ L f g a ρ₀ ∧ Ec_eval_d ω κ L f g b ρ₁ ∧
        (∀ i', M.mem i' m → ∃ x', Rd_entry_d i' x' b ∧
          ∀ y w, Rd_entry_d i' y ρ₀ → Rd_entry_d i' w ρ₁ → y = w) ∧
        (∀ j x' y w, Rd_entry_d j x' b → Rd_entry_d j y ρ₀ → Rd_entry_d j w ρ₁ → y = w) ∧
        (∀ x', (∃ j, Rd_entry_d j x' a) → (∃ l, Rd_entry_d l x' b) →
          ∃ n', Rd_entry_d n' x' f ∧ ∀ s' t', Rd_entry_d n' s' g → Rd_entry_d n' t' g → s' = t') := by
  have haS : M.mem a S := (table.supports.bound_l ra).2
  have hbS : M.mem b S := (table.entry_supports.bound_l eb).2
  have hTC : M.mem T C := (table.entry_tests.bound_l eT).2
  obtainₛ A₀, aGraph₀, aRead₀ := ⟪j ∈ ω ↦ sup ∈ S | sup = a⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ A₁, aGraph₁, aRead₁ := ⟪j ∈ ω ↦ sup ∈ S | sup = b⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ B₀, bGraph₀, bRead₀ := ⟪j ∈ ω ↦ tst ∈ C | tst = T⟫ using (kp_pair_l (ZF.modelsKP Z))
  have a₀ : Fn0_d ω S A₀ := fn0_of_function_l (ZF.modelsKP Z) aGraph₀
  have a₁ : Fn0_d ω S A₁ := fn0_of_function_l (ZF.modelsKP Z) aGraph₁
  have b₀ : Fn0_d ω C B₀ := fn0_of_function_l (ZF.modelsKP Z) bGraph₀
  obtain_dep ⟨z₀, _, hz₀ω⟩ := owner.omega.1.1
  have hza : Rd_entry_d z₀ a A₀ := (aRead₀ z₀ a).mpr ⟨hz₀ω, rfl⟩
  have hzb : Rd_entry_d z₀ b A₁ := (aRead₁ z₀ b).mpr ⟨hz₀ω, rfl⟩
  have hzT : Rd_entry_d z₀ T B₀ := (bRead₀ z₀ T).mpr ⟨hz₀ω, rfl⟩
  have large₀ : ∀ j sup tst U, Rd_entry_d j sup A₀ → Rd_entry_d j tst B₀ →
      Rd_entry_d sup U F → M.mem tst U := by
    intro j sup tst U hsup htst hU
    obtain_dep ⟨_, hsup'⟩ := (aRead₀ j sup).mp hsup
    obtain_dep ⟨_, htst'⟩ := (bRead₀ j tst).mp htst
    have hU' : Rd_entry_d a U F := Eq.mp (congrArg (fun t => Rd_entry_d t U F) hsup') hU
    exact Eq.mp (congrArg (fun t => M.mem t U) htst'.symm) (largeRow U hU')
  have large₁ : ∀ j sup tst U, Rd_entry_d j sup A₁ → Rd_entry_d j tst B₀ →
      Rd_entry_d sup U F → M.mem tst U := by
    intro j sup tst U hsup htst hU
    obtain_dep ⟨_, hsup'⟩ := (aRead₁ j sup).mp hsup
    obtain_dep ⟨_, htst'⟩ := (bRead₀ j tst).mp htst
    have hU' : Rd_entry_d b U F := Eq.mp (congrArg (fun t => Rd_entry_d t U F) hsup') hU
    exact Eq.mp (congrArg (fun t => M.mem t U) htst'.symm) (largeEntry U hU')
  obtain_dep ⟨f, g, hfV, hgV, ff, fg, _, _, leftRealize, rightRealize, shared, _⟩ :=
    js_cover_countable_bad_tree_closed_cross_support_realization_l Z owner rank limit loc hW
      power seq a₀ a₁ b₀ b₀ large₀ large₁
  obtain_dep ⟨ρ₀, hρ₀T, hρ₀⟩ := leftRealize z₀ a T hza hzT
  obtain_dep ⟨ρ₁, hρ₁T, hρ₁⟩ := rightRealize z₀ b T hzb hzT
  obtain_dep ⟨env, henv, repr, candidateAssign⟩ :=
    js_cover_countable_bad_tree_source_assignment_l Z owner.omega hX hm theory hDX hωX hV₀X
      table hr hE compatible candidateTotal readCompat rowMembers
  have hp := table.row_spec r n p rn rp
  have hin : M.mem i n := (hp.bound_l ie).1
  have hnω : M.mem n ω := (table.lengths.bound_l rn).2
  have hiω : M.mem i ω := owner.omega.transitive (ZF.modelsKP Z) n hnω i hin
  obtain_dep ⟨_, x, _, _, _, ix⟩ := candidateAssign v a' hv candidate i hiω
  obtain_dep ⟨m₀, rm₀, read⟩ := js_cover_countable_bad_tree_query_row_l Z readCompat candidate
  have sameN : m₀ = n := (fn0_function_l (ZF.modelsKP Z) table.lengths).1.2 r m₀ n rm₀ rn
  subst m₀
  obtain_dep ⟨_, raw | outside⟩ := (read i x).mp ix
  · have value : Jcf_parameter_value_d ω V₀ L X f₀ v D A Len RowParams PA PB PG PJ r n i x :=
      raw.2
    have hxX : M.mem x X := jcf_parameter_value_bound_l Z table value
    obtain_dep ⟨a₁, p₁, e₁, b₁, T₁, hf, pq, m, t, ra₁, _, rp₁, ie₁, eb₁, eT₁, ehf, epq,
      hm, fq, qb, _, _, _, eval, htT, hx⟩ :=
      js_cover_countable_bad_tree_original_test_point_l Z value
    have sameA := (fn0_function_l (ZF.modelsKP Z) table.supports).1.2 r a₁ a ra₁ ra
    subst a₁
    have sameP := (fn0_function_l (ZF.modelsKP Z) table.parameters).1.2 r p₁ p rp₁ rp
    subst p₁
    have sameE := (fn0_function_l (ZF.modelsKP Z) hp).1.2 i e₁ e ie₁ ie
    subst e₁
    have sameB := (fn0_function_l (ZF.modelsKP Z) table.entry_supports).1.2 e b₁ b eb₁ eb
    subst b₁
    have sameT := (fn0_function_l (ZF.modelsKP Z) table.entry_tests).1.2 e T₁ T eT₁ eT
    subst T₁
    have sub : M.MemberSubset b a := table.row_cover r a n p i e b ra rn rp ie eb
    refine ⟨f, g, env, x, hf, pq, m, t, hfV, hgV, ff, fg, henv, repr, ix, hxX, value,
      ehf, epq, hm, fq, qb, eval, htT, hx, ?_⟩
    refine ⟨ρ₀, ρ₁, hρ₀T, hρ₁T, hρ₀, hρ₁, ?_, ?_, ?_⟩
    · exact js_cover_countable_bad_tree_fiber_projection_agreement_l Z ff fg sub hρ₀ hρ₁ qb
    · intro j x' y w hjx hy hw
      exact jbcf_eval_nested_output_l Z ff fg sub hρ₀ hρ₁ hjx hy hw
    · intro x' ⟨j, hjx⟩ ⟨l, hlx⟩
      exact shared x' ⟨z₀, a, j, hza, hjx⟩ ⟨z₀, b, l, hzb, hlx⟩
  · exact (outside.1 hin).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
