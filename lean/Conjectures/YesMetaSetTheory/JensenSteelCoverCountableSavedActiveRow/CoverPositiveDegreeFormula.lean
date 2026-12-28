import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableSavedActiveRow.CoverPositiveDegreeTest
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterBounds
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery

/-! # 有限支撑上的正度公式真值

施加层的标准参数和原投影生成上一层时，用规范名字把公式、参数和
支撑编号编译为实际主码查询。真值集在约化载体中，并带有原公式的逐点读法。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从上一约化层的任意带有限参数 Σ₁ 公式构造正度支撑真值集。 -/
theoremₛ Ra_r1_d.cover_positive_support_formula_l
    {ω A α c C R ρ p β Y Q d S κ n D : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (level : Ja_value_d A α C)
    (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (stage : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β Y Q d S)
    (closed : Ra_closed_d Q Y) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (pC : M.mem p C) (generated : Ra_r1_gen_d (ZF.modelsKP Z) ω c C ρ p)
    (κρ : M.mem κ ρ) (lim : M.IsLimitOrdinal κ)
    (nw : M.mem n ω) (space : Ep_space_d κ n D)
    {m : Nat} {φ : Formula 1 (m + 1)} (hφ : Pr_sigma1_d φ) (cφ : φ.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) pred.1.2.1) m) :
    ∃ dY : M.mem D Y, ∃ T, M.mem T Y ∧ ∀ x, M.mem x T ↔
      ∃ hx : M.mem x D, Formula.satisfies
        (η.push ⟨x, ja_value_trans_l (ZF.models_kpi_l Z) level D (stage.initial D dY) x hx⟩) φ := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) pred.1.2.1
  have trans := ja_value_trans_l (ZF.models_kpi_l Z) level
  have lowC x (hx : M.mem x ρ) := stage.initial x ((stage.height x).mp hx).1
  have limρ := ja_pr1_limit_l Z hw oa level lowC projectum
  obtain_dep ⟨e, dY, eY, index, tests⟩ := Ra_r1_d.cover_positive_support_tests_l Z hw stage closed projectum κρ lim nw space
  have dC := stage.initial D dY
  have eC := stage.initial e eY
  let ρ₀ : Env N (m + 2) := ⟨Fin.cases ⟨D, dC⟩ (Fin.cases ⟨e, eC⟩ η.bound), η.free⟩
  let guard : Formula 1 (m + 4) := .conj (.mem .newest (.bound 2))
    (rd_entry0_m .newest (.bound 1) (.bound 3))
  let arg : Fin (m + 1) → Term (m + 4) := Fin.cases .newest (fun j => .bound j.succ.succ.succ.succ)
  have dg : guard.IsDelta0 := .conj (.mem ..) (rd_entry0_delta_l ..)
  have cg : guard.FreeClosed := ⟨⟨rfl, rfl⟩, rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩
  obtain_dep ⟨ψ, hψ, cψ, read⟩ := pr_s1_guard_l (.pure dg) (pr_base_closed_l guard cg) (hφ.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (Fin.cases rfl (fun _ => rfl)) φ).mpr cφ)
  obtain_dep ⟨a, l, F, r, i, b, f, ha, iw, bw, ff, query⟩ := pr_s1_query_l Z hw pred trans
    (fun _ h => h) pC (.existsE hψ) cψ ρ₀ (fun j => (ρ₀.bound j).property)
  have fC := rd_finite_seq_mem_l Z hw (ja_value_closed_l (ZF.models_kpi_l Z) oa level).1 pC bw ff
  obtain_dep ⟨a', l', F', r', i', b', f', ha', iw', bw', ff', replay⟩ :=
    generated.recode_l Z hw oa level pred limρ lowC pC pC ha iw fC
  obtain_dep ⟨T, tY, result⟩ := tests a' l' F' r' i' b' f' ha' iw' bw' ff'
  have row (z x : N.Domain) : Formula.satisfies ((ρ₀.push z).push x) ψ ↔
      (M.mem x.val D ∧ Rd_entry_d x.val z.val e) ∧ Formula.satisfies (η.push x) φ := by
    have base : Formula.satisfies ((ρ₀.push z).push x) (pr_base_m guard) ↔
        M.mem x.val D ∧ Rd_entry_d x.val z.val e := by
      rw [pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred trans _ _ dg]
      simp only [guard, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1, pr_eval_l] <;> rfl
    have truth : Formula.satisfies ((ρ₀.push z).push x) (φ.bind arg) ↔ Formula.satisfies (η.push x) φ := by
      refine (Formula.satisfies_bind_closed_l ⟨φ, cφ⟩ _ .newest arg).trans ?_
      apply Formula.closed_env_l _ cφ
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    exact (read ((ρ₀.push z).push x)).trans (and_congr base truth)
  have test (z : N.Domain) : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C p a' i' f' z.val ↔
      ∃ x : N.Domain, (M.mem x.val D ∧ Rd_entry_d x.val z.val e) ∧ Formula.satisfies (η.push x) φ :=
    (replay z.val z.property).trans ((query z).trans ((Formula.satisfies_exists_iff ..).trans
      (exists_congr fun x => row z x)))
  have zC {x z : M.Domain} (xz : Rd_entry_d x z e) :=
    lowC z (projectum.1.transitive κ κρ z (index.1.output_mem_of_pairMember xz))
  refine ⟨dY, T, tY, fun x => (result x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨xD, z, xz, yes⟩
    obtain_dep ⟨y, ⟨_, yz⟩, truth⟩ := (test ⟨z, zC xz⟩).mp yes
    have eq := index.2 y.val x z yz xz
    have same : y = ⟨x, trans D dC x xD⟩ := Subtype.ext eq
    exact ⟨xD, same ▸ truth⟩
  · rintro ⟨xD, truth⟩
    obtain_dep ⟨z, _, xz⟩ := index.1.2.2 x xD
    exact ⟨xD, z, xz, (test ⟨z, zC xz⟩).mpr
      ⟨⟨x, trans D dC x xD⟩, ⟨xD, xz⟩, truth⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
