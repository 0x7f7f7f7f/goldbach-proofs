import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapClosurePoint

/-! # 4.31 闭合点的后继越界证书

本模块从同一张真实历史图证明索引不超过遗漏点，并在极限闭点处选出
最初越过低参数的实际遗漏点。固定点行还直接给出闭点所需的逐行封闭性。
最终消费者只保留种子递减、有限标准形和旧壳司寇伦见证接口，不再另外
假设遗漏点在闭点下无界。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 真实遗漏点序列满足 `i ≤ bᵢ`；否则在更小索引 `bᵢ` 处已有更小反例。 -/
theoremₛ js_thick_gap_index_le_gap_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hΩ : M.IsOrdinal Ω) :
    ∀ i b, Rd_entry_d i b B → i = b ∨ M.mem i b := by
  intro i b hb
  have fn := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.gaps
  have hi := fn.input_mem_of_pairMember hb
  have hbΩ (i b : M.Domain) (hi : M.mem i length) (row : Rd_entry_d i b B) :
      M.mem b Ω := by
    obtain_dep ⟨J, _, hJ⟩ := history.hulls.2.1 i hi
    exact (history.firstGaps i J b hJ row).1
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) (history.lengthOrdinal.mem hi) (hΩ.mem (hbΩ i b hi hb)) with eq | ib | bi
  · exact .inl eq
  · exact .inr ib
  · obtainₛ bad, read := ⟪j ∈ length | ∃ d ∈ j, Rd_entry_d(j,d,B)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
    obtain_dep ⟨j, jBad, least⟩ := history.lengthOrdinal.least_eq_l (ZFC.models_zf_l V).1
      (fun x hx => ((read x).mp hx).1) ⟨i, (read i).mpr ⟨hi, b, bi, hb⟩⟩
    obtain_dep ⟨jLength, d, dj, jd⟩ := (read j).mp jBad
    have dLength := history.lengthOrdinal.transitive j jLength d dj
    obtain_dep ⟨e, _, de⟩ := history.gaps.2.1 d dLength
    have ed := history.increasing d j e d dj de jd
    rcases least d ((read d).mpr ⟨dLength, e, ed, de⟩) with eq | jd'
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) j (eq.symm ▸ dj)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) j ((history.lengthOrdinal.mem jLength).transitive d dj j jd')).elim

/-- 在极限 `ν` 中，任意低参数 `c` 都有最初越过它的实际历史遗漏点。 -/
theoremₛ js_thick_gap_first_crossing_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B ν c : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hΩ : M.IsOrdinal Ω)
    (hν : M.IsLimitOrdinal ν)
    (νlength : M.mem ν length)
    (cν : M.mem c ν) :
    ∃ ξ b, M.mem ξ ν ∧ Rd_entry_d ξ b B ∧ M.mem c b ∧
      ∀ η a, M.mem η ξ → Rd_entry_d η a B → ¬ M.mem c a := by
  have indexLe := js_thick_gap_index_le_gap_l V history hΩ
  have crossing : ∃ ξ, M.mem ξ ν ∧ ∃ b, Rd_entry_d ξ b B ∧ M.mem c b := by
    obtain_dep ⟨ξ, ξν, cξ⟩ := hν.2.2 c cν
    have ξlength : M.mem ξ length := history.lengthOrdinal.transitive ν νlength ξ ξν
    obtain_dep ⟨b, _, hb⟩ := history.gaps.2.1 ξ ξlength
    obtain_dep ⟨J, _, hJ⟩ := history.hulls.2.1 ξ ξlength
    have hbOrdinal : M.IsOrdinal b := hΩ.mem (history.firstGaps ξ J b hJ hb).1
    rcases indexLe ξ b hb with same | ξb
    · exact ⟨ξ, ξν, b, hb, same ▸ cξ⟩
    · exact ⟨ξ, ξν, b, hb, hbOrdinal.transitive ξ ξb c cξ⟩
  obtainₛ crossings, read := ⟪j ∈ ν | ∃ a, Rd_entry_d(j,a,B) ∧ c ∈ a⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨ξ, ξν, b, hb, hcb⟩ := crossing
  obtain_dep ⟨j, jCross, least⟩ := hν.1.least_eq_l (ZFC.models_zf_l V).1
    (fun x hx => ((read x).mp hx).1) ⟨ξ, (read ξ).mpr ⟨ξν, b, hb, hcb⟩⟩
  obtain_dep ⟨jν, a, ja, ca⟩ := (read j).mp jCross
  refine ⟨j, a, jν, ja, ca, ?_⟩
  intro i d ij id cd
  have iν := hν.1.transitive j jν i ij
  rcases least i ((read i).mpr ⟨iν, d, id, cd⟩) with eq | ji
  · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) j (eq.symm ▸ ij)
  · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) j ((hν.1.mem jν).transitive i ij j ji)

/-- 遗漏点图中的固定点行 `bν = ν` 给出闭点以下的逐行封闭性。 -/
theoremₛ js_thick_gap_fixed_gap_closed_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B ν : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (fixed : Rd_entry_d ν ν B) :
    ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν := by
  intro ξ b ξν hb
  exact history.increasing ξ ν b ν ξν hb fixed

private theoremₛ js_gap_term_value_mem_hull_of_closed_l
    {ω X T K A J term e d y : M.Domain}
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J)
    (eJ : M.mem e J) (params : ∀ i x, Rd_entry_d i x d → M.mem x J)
    (value : Js_gap_term_value_d V ω T K term e d y) : M.mem y J := by
  obtain_dep ⟨n, P, s, p, zero, hn, hf, _, read, tag, code, row⟩ := value
  have intoHull : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n J := by
    refine ⟨hf.1, hf.2.1, fun i hi => ?_⟩
    obtain_dep ⟨x, _, ix⟩ := hf.2.2 i hi
    have xJ : M.mem x J := by
      rcases (read i x).mp ix with ⟨_, rfl⟩ | ⟨j, _, jx⟩
      · exact eJ
      · exact params j x jx
    exact ⟨x, xJ, ix⟩
  exact hull.2.2.1 y ⟨n, s, term, p, hn, intoHull, tag, code, row⟩

/-- 闭点消费者：初次越界行由历史图和极限性直接得到，有限参数仍由
种子递减进入旧壳，并由后一种子进入下一厚壳。 -/
theoremₛ js_thick_gap_closure_point_not_mem_of_closed_l
    {ω Ω δ τ X allowed T D K Q g ν ν₁ ν₂ seedFamily hullFamily gapFamily
      G H B U zero b₀ : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g ν₂
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν)
    (hν₁Ordinal : M.IsOrdinal ν₁) (hν₁ : M.SuccessorOf ν₁ ν)
    (hν₂ : M.SuccessorOf ν₂ ν₁)
    (δX : M.MemberSubset δ X) (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (closed : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν)
    (decreasing : ∀ ξ η Aξ Aη, M.mem ξ η →
      Rd_entry_d ξ Aξ G → Rd_entry_d η Aη G → M.MemberSubset Aη Aξ)
    (finiteNormalForm :
      ∀ A seed hull,
        Rd_entry_d ν₁ A G →
        (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull →
        M.mem ν hull →
        ∃ c d term,
          M.mem c ν ∧
            (∃ n, M.mem n ω ∧ Fn0_d n A d) ∧
            Js_gap_term_value_d V ω T K term c d ν)
    (skolemWitness :
      ∀ A J b c d term ξ Aξ Jξ bξ,
        Rd_entry_d ν₁ A G →
        Rd_entry_d ν₁ J H →
        Rd_entry_d ν₁ b B →
        M.mem c ν →
        (∃ n, M.mem n ω ∧ Fn0_d n A d) →
        Js_gap_term_value_d V ω T K term c d ν →
        M.mem ξ ν →
        Rd_entry_d ξ Aξ G →
        Rd_entry_d ξ Jξ H →
        Rd_entry_d ξ bξ B →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Aξ Jξ →
        M.MemberSubset A Aξ →
        M.MemberSubset J Jξ →
        M.mem bξ ν →
        M.mem c bξ →
        M.mem ν b →
        M.mem bξ Jξ →
        M.mem b Jξ →
        (∀ i x, Rd_entry_d i x d → M.mem x Jξ) →
        ∃ e y,
          M.mem e Jξ ∧ M.mem e bξ ∧ M.mem bξ y ∧ M.mem y b ∧
            Js_gap_term_value_d V ω T K term e d y) :
    ∃ A seed hull,
      Rd_entry_d ν₁ A G ∧ Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A ∧
      (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull ∧ ¬ M.mem ν hull := by
  have νν₁ : M.mem ν ν₁ := hν₁.predecessor_mem
  have ν₁ν₂ : M.mem ν₁ ν₂ := hν₂.predecessor_mem
  have νν₂ : M.mem ν ν₂ := history.lengthOrdinal.transitive ν₁ ν₁ν₂ ν νν₁
  obtain_dep ⟨A, _, hA⟩ := history.seeds.2.1 ν₁ ν₁ν₂
  obtain_dep ⟨J, _, hJ⟩ := history.hulls.2.1 ν₁ ν₁ν₂
  obtain_dep ⟨b, _, hb⟩ := history.gaps.2.1 ν₁ ν₁ν₂
  have strongA := history.strong ν₁ A hA
  have AX : M.MemberSubset A X := fun x hx => δX x (strongA.1.1 x hx)
  have νX : M.MemberSubset ν X := fun x hx => ΩX x (hΩ.transitive ν νΩ x hx)
  obtainₛ seed, seedRead := ⟪x ∈ X | x ∈ ν ∨ x ∈ A⟫
  have seedUnion x : M.mem x seed ↔ M.mem x ν ∨ M.mem x A :=
    (seedRead x).trans ⟨And.right, fun h => ⟨h.elim (νX x) (AX x), h⟩⟩
  have seedX : M.MemberSubset seed X := fun x hx => ((seedRead x).mp hx).1
  obtain_dep ⟨_, _, hull, _, _, _, _, _, hullRelation⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (T := T) graph seedX
  refine ⟨A, seed, hull, hA, strongA, seedUnion, hullRelation, ?_⟩
  intro νhull
  obtain_dep ⟨c, d, term, cν, finite, termAt⟩ :=
    finiteNormalForm A seed hull hA seedUnion hullRelation νhull
  obtain_dep ⟨ξ, bξ, hξν, hbξ, cBelow, _⟩ :=
    js_thick_gap_first_crossing_l V history hΩ hν νν₂ cν
  have bξν : M.mem bξ ν := closed ξ bξ hξν hbξ
  have hξν₁ : M.mem ξ ν₁ := hν₁Ordinal.transitive ν νν₁ ξ hξν
  have hξν₂ : M.mem ξ ν₂ := history.lengthOrdinal.transitive ν₁ ν₁ν₂ ξ hξν₁
  obtain_dep ⟨Aξ, _, hAξ⟩ := history.seeds.2.1 ξ hξν₂
  obtain_dep ⟨Jξ, _, hJξ⟩ := history.hulls.2.1 ξ hξν₂
  have nextHull := history.oldHulls ν₁ A J hA hJ
  have oldHull := history.oldHulls ξ Aξ Jξ hAξ hJξ
  have seedDecrease : M.MemberSubset A Aξ := decreasing ξ ν₁ Aξ A hξν₁ hAξ hA
  have hullDecrease : M.MemberSubset J Jξ :=
    nextHull.2.2.2 Jξ
      (fun x hx => oldHull.1 x (seedDecrease x hx)) oldHull.2.2.1
  have nextFirst := history.firstGaps ν₁ J b hJ hb
  have oldFirst := history.firstGaps ξ Jξ bξ hJξ hbξ
  have bJξ : M.mem b Jξ := hullDecrease b nextFirst.2.1
  have bξJξ : M.mem bξ Jξ := oldFirst.2.1
  obtain_dep ⟨Jν, _, hJν⟩ := history.hulls.2.1 ν νν₂
  obtain_dep ⟨bν, _, hbν⟩ := history.gaps.2.1 ν νν₂
  have bνΩ := (history.firstGaps ν Jν bν hJν hbν).1
  have bνb := history.increasing ν ν₁ bν b νν₁ hbν hb
  have νb : M.mem ν b := by
    rcases hΩ.compare_eq_l (ZFC.models_zf_l V).1 νΩ bνΩ with same | less | greater
    · exact same.symm ▸ bνb
    · exact (hΩ.mem nextFirst.1).transitive bν bνb ν less
    · obtain_dep ⟨i, bi, hi, row, bνbi, _⟩ :=
        js_thick_gap_first_crossing_l V history hΩ hν νν₂ greater
      exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) bν
        ((hΩ.mem bνΩ).transitive bi (history.increasing i ν bi bν hi row hbν) bν bνbi)).elim
  obtain_dep ⟨n, hn, hd⟩ := finite
  have paramsOld : ∀ i x, Rd_entry_d i x d → M.mem x Jξ := by
    intro i x row
    exact js_finite_params_values_mem_hull_l V oldHull hd seedDecrease row
  obtain_dep ⟨e, y, eJξ, ebξ, bξy, yb, termAtE⟩ :=
    skolemWitness A J b c d term ξ Aξ Jξ bξ hA hJ hb cν ⟨n, hn, hd⟩ termAt
      hξν hAξ hJξ hbξ nextHull oldHull seedDecrease hullDecrease bξν cBelow νb
      bξJξ bJξ paramsOld
  have eQ : M.mem e Q :=
    js_gap_old_hull_below_mem_def_l V hΩ history hJξ hbξ eJξ ebξ
  have eJ : M.mem e J :=
    js_gap_def_mem_history_hull_l V δX thickSpec defSpec history hA hJ eQ
  have paramsNext : ∀ i x, Rd_entry_d i x d → M.mem x J := by
    intro i x row
    exact js_finite_params_values_mem_hull_l V nextHull hd (fun _ hx => hx) row
  have yJ := js_gap_term_value_mem_hull_of_closed_l V nextHull eJ paramsNext termAtE
  have yQ := js_gap_old_hull_below_mem_def_l V hΩ history hJ hb yJ yb
  have yΩ := hΩ.transitive b nextFirst.1 y yb
  have yb₀ := defBelowZeroGap y yΩ yQ
  have ybξ : M.mem y bξ := by
    have oz : M.IsOrdinal zero := Structure.IsOrdinal.of_no_members zeroEmpty
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) oz (hν.1.mem hξν) with eq | less | greater
    · have same := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.gaps).1.2 ξ b₀ bξ (eq ▸ zeroRow) hbξ
      exact same ▸ yb₀
    · exact (hΩ.mem oldFirst.1).transitive b₀
        (history.increasing zero ξ b₀ bξ less zeroRow hbξ) y yb₀
    · exact (zeroEmpty ξ greater).elim
  exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) bξ ((hΩ.mem oldFirst.1).transitive y ybξ bξ bξy)

/-- 若历史图在 `ν` 处有固定点行，则闭点封闭性也由同一图直接给出。 -/
theoremₛ js_thick_gap_closure_point_not_mem_of_fixed_gap_l
    {ω Ω δ τ X allowed T D K Q g ν ν₁ ν₂ seedFamily hullFamily gapFamily
      G H B U zero b₀ : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g ν₂
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν)
    (hν₁Ordinal : M.IsOrdinal ν₁) (hν₁ : M.SuccessorOf ν₁ ν)
    (hν₂ : M.SuccessorOf ν₂ ν₁)
    (δX : M.MemberSubset δ X) (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (fixed : Rd_entry_d ν ν B)
    (decreasing : ∀ ξ η Aξ Aη, M.mem ξ η →
      Rd_entry_d ξ Aξ G → Rd_entry_d η Aη G → M.MemberSubset Aη Aξ)
    (finiteNormalForm :
      ∀ A seed hull,
        Rd_entry_d ν₁ A G →
        (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull →
        M.mem ν hull →
        ∃ c d term,
          M.mem c ν ∧
            (∃ n, M.mem n ω ∧ Fn0_d n A d) ∧
            Js_gap_term_value_d V ω T K term c d ν)
    (skolemWitness :
      ∀ A J b c d term ξ Aξ Jξ bξ,
        Rd_entry_d ν₁ A G →
        Rd_entry_d ν₁ J H →
        Rd_entry_d ν₁ b B →
        M.mem c ν →
        (∃ n, M.mem n ω ∧ Fn0_d n A d) →
        Js_gap_term_value_d V ω T K term c d ν →
        M.mem ξ ν →
        Rd_entry_d ξ Aξ G →
        Rd_entry_d ξ Jξ H →
        Rd_entry_d ξ bξ B →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Aξ Jξ →
        M.MemberSubset A Aξ →
        M.MemberSubset J Jξ →
        M.mem bξ ν →
        M.mem c bξ →
        M.mem ν b →
        M.mem bξ Jξ →
        M.mem b Jξ →
        (∀ i x, Rd_entry_d i x d → M.mem x Jξ) →
        ∃ e y,
          M.mem e Jξ ∧ M.mem e bξ ∧ M.mem bξ y ∧ M.mem y b ∧
            Js_gap_term_value_d V ω T K term e d y) :
    ∃ A seed hull,
      Rd_entry_d ν₁ A G ∧ Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A ∧
      (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull ∧ ¬ M.mem ν hull := by
  exact js_thick_gap_closure_point_not_mem_of_closed_l V history hω hΩ hν hν₁Ordinal
    hν₁ hν₂ δX ΩX νΩ graph thickSpec defSpec zeroEmpty zeroRow defBelowZeroGap
    (js_thick_gap_fixed_gap_closed_l V history fixed) decreasing finiteNormalForm
    skolemWitness

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
