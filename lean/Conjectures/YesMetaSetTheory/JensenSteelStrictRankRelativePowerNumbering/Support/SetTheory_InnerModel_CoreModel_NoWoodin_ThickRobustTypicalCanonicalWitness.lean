import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalDisagreementQuerySchema

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

theoremₛ js_robust_typical_relation_set_exists_l
    {ω X T K term input d : M.Domain} :
    ∃ relation, ∀ θ, M.mem θ relation ↔
      M.mem θ X ∧ Js_gap_term_value_d V ω T K term input d θ := by
  obtainₛ relation, readRelation :=
    ⟪θ ∈ X | ∃ p, Js_gap_term_row_d(ω, T, K, term, input, d, θ, p)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  refine ⟨relation, fun θ => (readRelation θ).trans ?_⟩
  exact and_congr_right fun _ => (js_gap_term_value_iff_row_l V).symm

noncomputable def Js_robust_typical_relation_set
    (ω X T K term input d : M.Domain) : M.Domain :=
  Classical.choose (js_robust_typical_relation_set_exists_l V
    (ω := ω) (X := X) (T := T) (K := K) (term := term) (input := input) (d := d))

theoremₛ js_robust_typical_relation_set_read_l
    {ω X T K term input d : M.Domain} :
    ∀ θ, M.mem θ (Js_robust_typical_relation_set V ω X T K term input d) ↔
      M.mem θ X ∧ Js_gap_term_value_d V ω T K term input d θ := by
  intro θ
  exact Classical.choose_spec (js_robust_typical_relation_set_exists_l V
    (ω := ω) (X := X) (T := T) (K := K) (term := term) (input := input) (d := d)) θ

theoremₛ js_robust_typical_target_read_l
    {ω X T K term input d target θ : M.Domain}
    (hθX : M.mem θ X)
    (hTarget : Js_robust_typical_relation_set V ω X T K term input d = target) :
    M.mem θ target ↔ Js_gap_term_value_d V ω T K term input d θ := by
  rw [← hTarget]
  exact (js_robust_typical_relation_set_read_l V
    (ω := ω) (X := X) (T := T) (K := K) (term := term) (input := input) (d := d) θ).trans
      ⟨fun h => h.2, fun h => ⟨hθX, h⟩⟩

structure Js_robust_typical_rank_choice_d
    (stage rankSet ranks rank : M.Domain) : Prop where
  row : Rd_entry_d stage rankSet ranks
  member : M.mem rank rankSet
  least : ∀ r, M.mem r rankSet → rank = r ∨ M.mem rank r

structure Js_robust_typical_stage_choice_d
    (S S₄ ν criticals : M.Domain)
    (ξ critical reflectStage : M.Domain) : Prop where
  stageMem : M.mem ξ S₄
  stageBelow : M.mem ξ ν
  criticalRow : Rd_entry_d ξ critical criticals
  criticalBelow : M.mem critical ν
  least : ∀ η c, M.mem η S₄ → Rd_entry_d η c criticals →
    M.mem c ν → ξ = η ∨ M.mem ξ η
  reflectSucc : M.SuccessorOf reflectStage ξ
  reflectBelow : M.mem reflectStage ν

structure Js_robust_typical_canonical_description_d
    (ω source X R u C S T₀ D₀ K T term J : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) : Type u where
  stage : M.Domain
  rankSet : M.Domain
  ranks : M.Domain
  rank : M.Domain
  rankChoice : Js_robust_typical_rank_choice_d stage rankSet ranks rank
  d : M.Domain
  n : M.Domain
  P : M.Domain
  nω : M.mem n ω
  params : Fn0_d n P d
  paramsJ : ∀ i x, Rd_entry_d i x d → M.mem x J
  matrix : Js_gap_functional_term_matrix_d V ω source X R T₀ term d sourceModel
  input : M.Domain
  inputX : M.mem input X
  targets : M.Domain
  target : M.Domain
  targetEq : Js_robust_typical_relation_set V ω X T K term input d = target
  low : M.Domain
  lowEnum : M.Domain
  lowEnumFn : Fn0_d ω low lowEnum
  lowX : M.MemberSubset low X

theoremₛ js_robust_typical_canonical_initial_disagreement_l
    {ω source X R u C S T₀ D₀ K T term b J lowIndex θν θξ : M.Domain}
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (descξ : Js_robust_typical_canonical_description_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel)
    (descν : Js_robust_typical_canonical_description_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel)
    (hinput : descν.input = descξ.input)
    (hinputB : M.mem descξ.input b)
    (hlowBξ : M.MemberSubset descξ.low b)
    (hlowIndexω : M.mem lowIndex ω)
    (hlowν : Rd_entry_d lowIndex θν descν.lowEnum)
    (hlowξ : Rd_entry_d lowIndex θξ descξ.lowEnum)
    (hposν : M.mem θν descν.target)
    (hpattern : M.mem θν descν.target ↔ M.mem θξ descξ.target)
    (hfail : ¬ M.mem θξ descν.target) :
    Js_robust_disagreement_d V ω T K term descξ.d descν.d b θξ descξ.input := by
  have hθξlow : M.mem θξ descξ.low :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) descξ.lowEnumFn).output_mem_of_pairMember hlowξ
  have hθξX : M.mem θξ X := descξ.lowX θξ hθξlow
  have hposξ : M.mem θξ descξ.target := hpattern.mp hposν
  have hvalueξ : Js_gap_term_value_d V ω T K term descξ.input descξ.d θξ :=
    (js_robust_typical_target_read_l V hθξX descξ.targetEq).mp hposξ
  have hnotν : ¬ Js_gap_term_value_d V ω T K term descν.input descν.d θξ := by
    intro hValue
    exact hfail ((js_robust_typical_target_read_l V hθξX descν.targetEq).mpr hValue)
  have hnot₁ : ¬ Js_gap_term_value_d V ω T K term descξ.input descν.d θξ := by
    simpa only [hinput] using hnotν
  exact ⟨hlowBξ θξ hθξlow, hinputB, hvalueξ, hnot₁⟩

theoremₛ js_robust_typical_canonical_witness_reflect_l
    {ω source X R u C S T₀ D₀ K T term b J H B S₄ ν criticals
      ξ critical reflectStage targetIndex lowIndex θν θξ : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (termMem : M.mem term T)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X)
    (hbX : M.MemberSubset b X)
    (stageChoice : Js_robust_typical_stage_choice_d S S₄ ν criticals ξ critical reflectStage)
    (hJ : Rd_entry_d reflectStage J H)
    (hb : Rd_entry_d reflectStage b B)
    (hbJ : M.mem b J)
    (descξ : Js_robust_typical_canonical_description_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel.1)
    (descν : Js_robust_typical_canonical_description_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel.1)
    (hinput : descν.input = descξ.input)
    (hinputB : M.mem descξ.input b)
    (hlowBξ : M.MemberSubset descξ.low b)
    (htargetIndexω : M.mem targetIndex ω)
    (htargetν : Rd_entry_d targetIndex descν.target descν.targets)
    (htargetξ : Rd_entry_d targetIndex descξ.target descξ.targets)
    (hlowIndexω : M.mem lowIndex ω)
    (hlowν : Rd_entry_d lowIndex θν descν.lowEnum)
    (hlowξ : Rd_entry_d lowIndex θξ descξ.lowEnum)
    (hposν : M.mem θν descν.target)
    (hpattern : M.mem θν descν.target ↔ M.mem θξ descξ.target)
    (hfail : ¬ M.mem θξ descν.target) :
    ∃ θ μ, M.mem θ J ∧ M.mem μ J ∧
      Js_robust_disagreement_d V ω T K term descξ.d descν.d b θ μ := by
  have hdis₀ : Js_robust_disagreement_d V ω T K term descξ.d descν.d b θξ descξ.input :=
    js_robust_typical_canonical_initial_disagreement_l V sourceModel.1 descξ descν
      hinput hinputB hlowBξ hlowIndexω hlowν hlowξ hposν hpattern hfail
  have params₁J : ∀ j, M.mem (descν.matrix.q j) J :=
    fun j => descν.paramsJ _ _ (descν.matrix.paramRow j)
  exact js_robust_typical_disagreement_reflect_from_matrices_l V
    (d₀ := descξ.d) (d₁ := descν.d) (b := b) (J := J)
    hω sourceModel skolem descξ.matrix descν.matrix termMem tv
    hullSubset hbX descξ.nω descξ.params descξ.paramsJ params₁J hbJ
    descξ.inputX hdis₀

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
