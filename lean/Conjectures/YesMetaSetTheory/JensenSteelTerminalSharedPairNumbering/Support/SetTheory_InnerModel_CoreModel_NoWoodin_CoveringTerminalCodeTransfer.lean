import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerRelativePowersetLocalEnumeration

/-! # 从拥有者内的短扩张子码恢复 W 中的标签图

已有生产者返回同一个 `C ⊆ μ`，但配对编号 `e` 只已知属于拥有者。这里不在
`W` 中使用 `e`，而在 `W` 中用另一个配对编号 `q : μ × μ → μ` 对 `C` 做有界
分离，得到以序数为标签的图。坐标单射和共同的配对编号运输给出它与实际短
扩张子行的逐点等价；无需假定两张已解码图相等。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 用 `W` 中的抽象配对编号解码拥有者内的短扩张子码。

`common` 只比较实际配对 `d = (p,t)` 在拥有者编号 `e` 下的码与标签配对在
`q` 下的码。它不要求 `e`、`D`、原支撑 `a` 或实际支撑空间属于 `W`。结论中的
每个标签 section 也由 `W` 中的有界分离得到。 -/
theoremₛ js_cover_owner_short_extender_code_decode_l
    {ω μ K' W S C q P H T F e D f g : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' W S)
    (hCW : M.mem C W)
    (hqW : M.mem q W) (hPW : M.mem P W)
    (productP : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) P μ μ)
    (numberQ : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q P μ)
    (productD : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D H T)
    (numberE : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D μ)
    (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f H μ)
    (hfi : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) f)
    (hg : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g T μ)
    (hgi : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) g)
    (decode : ∀ i, M.mem i C ↔ M.mem i μ ∧
      ∃ d p t U, M.mem d D ∧ KPair_d M d p t ∧ M.mem p H ∧ M.mem t T ∧
        Rd_entry_d p U F ∧ M.mem t U ∧ Rd_entry_d d i e)
    (common : ∀ p t α β d r,
      M.mem p H → M.mem t T →
      Rd_entry_d p α f → Rd_entry_d t β g →
      KPair_d M d p t → Rd_entry_d d r e →
      ∃ z, KPair_d M z α β ∧ Rd_entry_d z r q) :
    ∃ Γ, M.mem Γ W ∧ M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) Γ ∧
      (∀ z, M.mem z Γ ↔ M.mem z P ∧ ∃ r, M.mem r C ∧ Rd_entry_d z r q) ∧
      (∀ α, M.mem α μ → ∃ S, M.mem S W ∧ M.MemberSubset S μ ∧
        ∀ β, M.mem β μ →
          (M.mem β S ↔ ∃ z, KPair_d M z α β ∧ M.mem z Γ)) ∧
      ∀ p t, M.mem p H → M.mem t T →
        ((∃ U, Rd_entry_d p U F ∧ M.mem t U) ↔
          ∃ α β z, Rd_entry_d p α f ∧ Rd_entry_d t β g ∧
            KPair_d M z α β ∧ M.mem z Γ) := by
  obtain_dep ⟨c, model⟩ := root.code
  have hμW : M.mem μ W := root.cardinal_mem
  let ρ : Env M 2 := ⟨Fin.cases q (fun _ => C), fun _ => C⟩
  let φ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (rd_entry0_m (.bound 1) .newest (.bound 2)) }
  have read z : φ.denote ρ z ↔ ∃ r, M.mem r C ∧ Rd_entry_d z r q := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1] <;> rfl
  obtain_dep ⟨Γ, hΓW, hΓspec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega root.transitive
    model root.theory φ (by
      simp only [schema_read, φ]
      exact .existsMem _ (rd_entry0_delta_l ..))
    ρ (Fin.cases hqW (fun _ => hCW)) hPW
  have rows z : M.mem z Γ ↔ M.mem z P ∧ ∃ r, M.mem r C ∧ Rd_entry_d z r q :=
    (hΓspec z).trans (and_congr_right fun _ => read z)
  have rel : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) Γ := by
    intro z hz
    obtain_dep ⟨α, _, β, _, hzpair⟩ := (productP z).mp ((rows z).mp hz).1
    exact ⟨α, β, hzpair⟩
  have sections (α : M.Domain) (hα : M.mem α μ) :
      ∃ S, M.mem S W ∧ M.MemberSubset S μ ∧
        ∀ β, M.mem β μ →
          (M.mem β S ↔ ∃ z, KPair_d M z α β ∧ M.mem z Γ) := by
    let σ : Env M 2 := ⟨Fin.cases α (fun _ => Γ), fun _ => Γ⟩
    let ψ : UnarySchema 2 := {
      code := closedₛ Formula.existsMem (.bound 2) (kpair0_m .newest (.bound 2) (.bound 1)) }
    have readSection β : ψ.denote σ β ↔ ∃ z, M.mem z Γ ∧ KPair_d M z α β := by
      simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, kpair0_sat_l Z.1] <;> rfl
    obtain_dep ⟨S, hSW, hSspec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega root.transitive
      model root.theory ψ (by
        simp only [schema_read, ψ]
        exact .existsMem _ (kpair0_delta_l ..))
      σ (Fin.cases (root.transitive μ hμW α hα) (fun _ => hΓW)) hμW
    refine ⟨S, hSW, fun β hβ => ((hSspec β).mp hβ).1, ?_⟩
    intro β hβ
    exact (hSspec β).trans ((and_iff_right hβ).trans
      ((readSection β).trans ⟨fun ⟨z, hz, pair⟩ => ⟨z, pair, hz⟩,
        fun ⟨z, pair, hz⟩ => ⟨z, hz, pair⟩⟩))
  have hfnF := fn0_of_function_l (ZF.modelsKP Z) hf
  have hfnG := fn0_of_function_l (ZF.modelsKP Z) hg
  have hfnE := fn0_of_function_l (ZF.modelsKP Z) numberE.1
  refine ⟨Γ, hΓW, rel, rows, sections, ?_⟩
  intro p t hp ht
  constructor
  · rintro ⟨U, hpU, htU⟩
    obtain_dep ⟨d, hd⟩ := (kp_pair_l (ZF.modelsKP Z)).total p t
    have hdD : M.mem d D := (productD d).mpr ⟨p, hp, t, ht, hd⟩
    obtain_dep ⟨r, hrμ, hdr⟩ := hfnE.2.1 d hdD
    have hrC : M.mem r C := (decode r).mpr
      ⟨hrμ, d, p, t, U, hdD, hd, hp, ht, hpU, htU, hdr⟩
    obtain_dep ⟨α, _, hα⟩ := hfnF.2.1 p hp
    obtain_dep ⟨β, _, hβ⟩ := hfnG.2.1 t ht
    obtain_dep ⟨z, hzpair, hzr⟩ := common p t α β d r hp ht hα hβ hd hdr
    have hzP : M.mem z P := numberQ.1.input_mem_of_pairMember hzr
    have hzΓ : M.mem z Γ := (rows z).mpr ⟨hzP, r, hrC, hzr⟩
    exact ⟨α, β, z, hα, hβ, hzpair, hzΓ⟩
  · rintro ⟨α, β, z, hα, hβ, hzpair, hzΓ⟩
    obtain_dep ⟨hzP, r, hrC, hzr⟩ := (rows z).mp hzΓ
    obtain_dep ⟨_, d, p', t', U, hdD, hd, hp', ht', hp'U, ht'U, hdr⟩ := (decode r).mp hrC
    obtain_dep ⟨α', _, hα'⟩ := hfnF.2.1 p' hp'
    obtain_dep ⟨β', _, hβ'⟩ := hfnG.2.1 t' ht'
    obtain_dep ⟨z', hz'pair, hz'r⟩ := common p' t' α' β' d r hp' ht' hα' hβ' hd hdr
    have hzz' : z = z' := numberQ.2 z z' r hzr hz'r
    subst z'
    obtain_dep ⟨hαeq, hβeq⟩ := kpair_injective_l M hzpair hz'pair
    have hα'_α : Rd_entry_d p' α f := by
      simpa only [← hαeq] using hα'
    have hβ'_β : Rd_entry_d t' β g := by
      simpa only [← hβeq] using hβ'
    have hpp' : p = p' := hfi p p' α hα hα'_α
    have htt' : t = t' := hgi t t' β hβ hβ'_β
    subst p'
    subst t'
    exact ⟨U, hp'U, ht'U⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
