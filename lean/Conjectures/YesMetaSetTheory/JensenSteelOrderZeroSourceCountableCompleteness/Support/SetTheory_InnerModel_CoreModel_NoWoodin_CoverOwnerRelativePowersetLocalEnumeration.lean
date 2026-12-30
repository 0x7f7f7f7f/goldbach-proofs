import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerFirstDisagreementRankNumberings

/-! # 真实编号秩层内的相对幂集本地枚举

取源内一个由序数 `γ` 实际编号的真实秩层 `U`。若 `U` 含有实际相对幂集 `A`，
则 `A` 的每个成员都在 `U` 中。沿 `γ` 扫描 `U` 的编号，命中 `A` 时输出该成员，
未命中时输出空子集。统一化在源内取出总函数，故枚举图本身属于源。
当 `γ < L < χ` 时，所得编号长度直接低于比较临界点 `χ`。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在编号真实秩层中用空子集补足扫描，得到源内实际相对幂集的总枚举。 -/
theoremₛ js_owner_relative_power_default_enumeration_l
    {ω μ K W R L α U γ e A χ empty : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K W R)
    (hU : M.mem U W) (rankU : Vr_d W α U)
    (hγL : M.mem γ L) (hLχ : M.mem L χ) (hχ : M.IsOrdinal χ)
    (hγW : M.mem γ W) (heW : M.mem e W)
    (numbered : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e γ U)
    (hAU : M.mem A U) (power : Source_d W μ A) (emptyA : M.mem empty A) :
    ∃ β b, M.mem β χ ∧ M.mem A W ∧ Source_d U μ A ∧ M.mem b W ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) b β A ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) b β A := by
  obtain_dep ⟨c, model⟩ := source.code
  have hUW : M.TransitiveSet U := rankU.transitive_l source.transitive hU
  have hAU_sub : M.MemberSubset A U := fun C hC => hUW A hAU C hC
  have hAW : M.mem A W := source.transitive U hU A hAU
  have hemptyW : M.mem empty W := source.transitive A hAW empty emptyA
  have layerPower : Source_d U μ A := by
    intro C
    constructor
    · intro hC
      exact ⟨hAU_sub C hC, ((power C).mp hC).2⟩
    · rintro ⟨hCU, hCμ⟩
      exact (power C).mpr ⟨source.transitive U hU C hCU, hCμ⟩
  let ρ : Env M 4 :=
    ⟨Fin.cases e (Fin.cases U (Fin.cases A (fun _ => empty))), fun _ => A⟩
  let φ : BinarySchema 4 := { code := closedₛ (Formula.existsMem (.bound 3)
    (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
      (.disj (Formula.extensionalEq .newest (.bound 1))
        (.conj (Formula.extensionalEq (.bound 1) (.bound 6))
          (.neg (.mem .newest (.bound 5))))))) }
  have sat x y : φ.denote ρ x y ↔ ∃ p, M.mem p U ∧ Rd_entry_d x p e ∧
      (p = y ∨ (y = empty ∧ ¬ M.mem p A)) := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_disj_iff,
      Formula.satisfies_extensionalEq_iff_eq Z.1, Formula.satisfies_neg_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1]
    rfl
  have total : ∀ x, M.mem x γ → ∃ y, M.mem y A ∧ φ.denote ρ x y := by
    intro x hx
    obtain_dep ⟨p, hpU, hxp⟩ := numbered.1.1.2.2 x hx
    by_cases hpA : M.mem p A
    · exact ⟨p, hpA, (sat x p).mpr ⟨p, hpU, hxp, Or.inl rfl⟩⟩
    · exact ⟨empty, emptyA, (sat x empty).mpr ⟨p, hpU, hxp, Or.inr ⟨rfl, hpA⟩⟩⟩
  obtain_dep ⟨b, hbW, hbn, select⟩ :=
    sc_uniform_source_l Z source.omega source.transitive model source.theory φ
      (by
        simp only [schema_read, φ]
        exact .existsMem _ (.conj (rd_entry0_delta_l ..)
          (.disj (.atom ..) (.conj (.atom ..) (.neg (.mem ..))))))
      ρ (Fin.cases heW (Fin.cases hU (Fin.cases hAW (fun _ => hemptyW))))
      hγW hAW total
  have unique : ∀ x y z, M.mem y A → M.mem z A →
      φ.denote ρ x y → φ.denote ρ x z → y = z := by
    intro x y z hyA hzA hy hz
    obtain_dep ⟨p, _, hxp, hp⟩ := (sat x y).mp hy
    obtain_dep ⟨q, _, hxq, hq⟩ := (sat x z).mp hz
    have hpq : p = q := numbered.1.1.1.2 x p q hxp hxq
    subst q
    rcases hp with hpy | ⟨hyempty, hnot⟩
    · rcases hq with hqz | ⟨_, hnot⟩
      · exact hpy.symm.trans hqz
      · exact (hnot (hpy.symm ▸ hyA)).elim
    · rcases hq with hqz | ⟨hzempty, _⟩
      · exact (hnot (hqz.symm ▸ hzA)).elim
      · exact hyempty.trans hzempty.symm
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) b γ A := by
    intro C hCA
    obtain_dep ⟨i, hiγ, hiC⟩ := numbered.2 C (hAU_sub C hCA)
    obtain_dep ⟨y, hyA, hiy⟩ := hbn.2.1 i hiγ
    have hsatC := (sat i C).mpr ⟨C, hAU_sub C hCA, hiC, Or.inl rfl⟩
    have hyC : y = C := unique i y C hyA hCA (select i y hiy) hsatC
    exact ⟨i, hiγ, hyC ▸ hiy⟩
  have number : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) b γ A := fn0_function_l (ZF.modelsKP Z) hbn
  exact ⟨γ, b, hχ.transitive L hLχ γ hγL, hAW, layerPower, hbW, number, onto⟩

/-- 用本地默认枚举喂养已有的原根幂集编号消费者，返回拥有者内的短扩张子成员码。 -/
theoremₛ js_cover_owner_short_extender_code_return_of_local_power_numbering_l
    {ω κ K O R L F μ n a θ B H T g W S c d j χ χ' K' α U γ e A empty : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' W S)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W S) (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d O R)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W O j) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W j χ χ')
    (hμχ : M.mem μ χ)
    (hU : M.mem U W) (rankU : Vr_d W α U)
    (hγL : M.mem γ L) (hLχ : M.mem L χ)
    (hγW : M.mem γ W) (heW : M.mem e W)
    (numbered : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e γ U)
    (hAU : M.mem A U) (power : Source_d W μ A) (emptyA : M.mem empty A)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ L F)
    (hn : M.mem n ω) (support : Fn0_d n L a) (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ i, Rd_entry_d i x a))
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H)
    (hBO : M.mem B O) (hHO : M.mem H O) (hμL : M.mem μ L)
    (hωμ : M.MemberSubset ω μ)
    (hTO : M.mem T O) (hgO : M.mem g O) (idxT : Sc_index_d μ T g) :
    ∃ C e D, M.mem C W ∧ M.mem C O ∧ Rd_entry_d C C j ∧
      M.mem e O ∧ M.mem D O ∧ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D H T ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D μ ∧ M.MemberSubset C μ ∧
      ∀ i, M.mem i C ↔ M.mem i μ ∧
        ∃ p s t U, M.mem p D ∧ KPair_d M p s t ∧ M.mem s H ∧ M.mem t T ∧
          Rd_entry_d s U F ∧ M.mem t U ∧ Rd_entry_d p i e := by
  obtain_dep ⟨β, b, hβχ, hAW, _, hbW, number, onto⟩ :=
    js_owner_relative_power_default_enumeration_l Z root hU rankU hγL hLχ
      critical.ordinal hγW heW numbered hAU power emptyA
  exact js_cover_owner_short_extender_code_return_of_power_numbering_l Z owner
    root.transitive rootModel ownerModel compare critical hμχ hβχ hAW power hbW number onto
    locality hn support succ cut space hBO hHO hμL hωμ hTO hgO idxT

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
