import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverCountableBadTreeQueryAssignment
import YesMetaZFC.Model.SetTheory.Source.FinitePartial

/-! # §5.22 坏树原代表函数与原有限投影的源内归属

`js_cover_countable_bad_tree_source_assignment_l` 的 `rowMembers` 逐行断言原代表
函数图 `h` 与原有限投影 `q` 属于源 `X`。本模块把这一前提拆成两半并分别处理。

* 原有限投影 `q`：`table.entry_projection` 给出 `m ∈ ω` 与 `Fn0_d m ω q`。把值域
  沿 `ω ⊆ X` 放大后，源内的有限函数图闭包 `sc_finite_partial_l` 直接给出 `q ∈ X`，
  这里不增加任何前提。
* 原代表函数图 `h`：`table.entry_functions` 给出 `h ∈ U`，`table.entry_types` 给出
  `Fn0_d Dom X h`。定义域 `Dom` 一般不是有限序数，值域又是整个源，故 `h ∈ X` 只能
  由函数图的持有者 `U` 落在源内读出。本模块把它写成一条整体包含前提
  `M.MemberSubset U X`，并只涉及模型函数的持有者，与测试持有者 `C` 及目标微层无关。

两半合起来精确给出 `rowMembers`，因此下面两个定理都不再把逐行源成员作为前提。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原有限投影属于源。行规格给出 `m ∈ ω` 与 `Fn0_d m ω q`，源内有限函数图闭包
    把这张有限图放进 `X`，不要求投影空间本身落在源内。 -/
theoremₛ jbqa_original_projection_mem_l
    {ω c V L X R Q D S C U A Len Params RowParams
      P PA PB PG Proj PJ f u e b T h q : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R) (hωX : M.mem ω X)
    (table : Js_countable_formula_environment_table_d
      Z ω V L X Q D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (eb : Rd_entry_d e b PA) (eT : Rd_entry_d e T PB)
    (eh : Rd_entry_d e h PG) (eq : Rd_entry_d e q PJ) :
    M.mem q X := by
  obtain_dep ⟨m, hmω, fq, _⟩ := table.entry_projection e b T h q eb eT eh eq
  exact sc_finite_partial_l Z hω hX hm theory hωX (hX ω hωX m hmω) hmω (fun _ hi => hi)
    (fq.mono_target_l (hX ω hωX))

/-- 原代表函数与原有限投影的逐行源成员。函数图一侧只读取持有者 `U` 的整体包含，
    投影一侧由源内有限函数图闭包给出。 -/
theoremₛ jbqa_original_row_members_l
    {ω c V L X R Q D S C U A Len Params RowParams
      P PA PB PG Proj PJ f u : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R) (hωX : M.mem ω X)
    (table : Js_countable_formula_environment_table_d
      Z ω V L X Q D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (functions : M.MemberSubset U X) :
    ∀ e h q, Rd_entry_d e h PG → Rd_entry_d e q PJ → M.mem h X ∧ M.mem q X := by
  intro e h q eh eq
  have he : M.mem e P := (table.entry_functions.bound_l eh).1
  obtain_dep ⟨b, _, eb⟩ := table.entry_supports.2.1 e he
  obtain_dep ⟨T, _, eT⟩ := table.entry_tests.2.1 e he
  exact ⟨functions h (table.entry_functions.bound_l eh).2,
    jbqa_original_projection_mem_l Z hω hX hm theory hωX table eb eT eh eq⟩

/-- 去掉逐行源成员前提的原源赋值构造。结论与
    `js_cover_countable_bad_tree_source_assignment_l` 完全相同。 -/
theoremₛ js_cover_countable_bad_tree_original_source_assignment_l
    {ω c V L X R D Q S C U A Len Params RowParams
      P PA PB PG Proj PJ f u r E W Compat : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R) (hDX : M.mem D X)
    (hωX : M.mem ω X) (hVX : M.mem V X)
    (table : Js_countable_formula_environment_table_d
      Z ω V L X Q D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (hr : M.mem r Q) (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X)
    (compatible : Fn0_d W E Compat)
    (candidateTotal : ∀ v, M.mem v D →
      ∃ a, M.mem a E ∧ Jcf_candidate_env_d W Compat r v a)
    (readCompat : ∀ w a, Rd_entry_d w a Compat ↔
      ∃ r v, KPair_d M w r v ∧ M.mem r Q ∧ M.mem v D ∧
        Jcf_environment_d (kp_pair_l (ZF.modelsKP Z)) ω V L X f v D A Len RowParams PA PB PG PJ u r a)
    (functions : M.MemberSubset U X) :
    ∃ env, M.mem env E ∧ Pe_repr_d (kp_pair_l (ZF.modelsKP Z)) ω D X R env ∧
      ∀ v a, M.mem v D → Jcf_candidate_env_d W Compat r v a → Pe_assign_d (kp_pair_l (ZF.modelsKP Z)) ω D X R env a v :=
  js_cover_countable_bad_tree_source_assignment_l Z hω hX hm theory hDX hωX hVX table hr hE
    compatible candidateTotal readCompat
    (jbqa_original_row_members_l Z hω hX hm theory hωX table functions)

/-- 去掉逐行源成员前提的有类型赋值重建。结论与
    `js_cover_countable_derived_measure_typed_signed_los_l` 完全相同。 -/
theoremₛ js_cover_countable_bad_tree_original_typed_signed_los_l
    {ω c X R D E o G p C T A z W Compat r PosTrace NegTrace
      U π seed n L K Y Pred Pred' D'
      V L₀ f₀ A₀ Len RowParams PA PB PG PJ u R₀ S₀ C₀ U₀ Params P₀ Proj : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X Pred Y Pred' π)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R) (uniform : Sc_uniform_d (kp_pair_l (ZF.modelsKP Z)) ω X R D)
    (hDX : M.mem D X) (closed : Rd_closed_d X)
    (imageD : Rd_entry_d D D' π) (hseedD' : M.mem seed D')
    (posIn : M.mem PosTrace X) (negIn : M.mem NegTrace X)
    (hvalue : Es_value_d (kp_pair_l (ZF.modelsKP Z)) π K L seed U) (ha : Fn0_d n L seed)
    (hD : ∀ s, M.mem s D ↔ Fn0_d n K s)
    (hG : ∀ g, M.mem g G ↔ M.mem g X ∧ Fn0_d D X g)
    (hModel : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X U R o G p C T)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X) (hA : Scode_d (kp_pair_l (ZF.modelsKP Z)) ω A)
    (hz : M.mem z A) (hωX : M.mem ω X) (hVX : M.mem V X)
    (table : Js_countable_formula_environment_table_d
      Z ω V L₀ X R₀ D S₀ C₀ U₀ A₀ Len Params RowParams P₀ PA PB PG Proj PJ f₀ u)
    (hr : M.mem r R₀)
    (compatible : Fn0_d W E Compat)
    (candidateTotal : ∀ v, M.mem v D →
      ∃ f, M.mem f E ∧ Jcf_candidate_env_d W Compat r v f)
    (posRead : ∀ v, M.mem v PosTrace ↔ M.mem v D ∧
      ∃ f, Jcf_candidate_env_d W Compat r v f ∧ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c z f)
    (negRead : ∀ v, M.mem v NegTrace ↔ M.mem v D ∧
      ∃ f, Jcf_candidate_env_d W Compat r v f ∧ ¬ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c z f)
    (readCompat : ∀ w f, Rd_entry_d w f Compat ↔
      ∃ r v, KPair_d M w r v ∧ M.mem r R₀ ∧ M.mem v D ∧
        Jcf_environment_d (kp_pair_l (ZF.modelsKP Z)) ω V L₀ X f₀ v D A₀ Len RowParams PA PB PG PJ u r f)
    (functions : M.MemberSubset U₀ X) :
    ∃ env e, M.mem env E ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e ω C ∧ Rs_eval_d (kp_pair_l (ZF.modelsKP Z)) ω D X R p env e ∧
      (Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω o z e → M.mem PosTrace U) ∧
      (¬ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω o z e → M.mem NegTrace U) :=
  js_cover_countable_derived_measure_typed_signed_los_l Z hω hX hY hm emb theory uniform hDX
    closed imageD hseedD' posIn negIn hvalue ha hD hG hModel hE hA hz hωX hVX table hr
    compatible candidateTotal posRead negRead readCompat
    (jbqa_original_row_members_l Z hω hX hm theory hωX table functions)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
