import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapSuccessorClosure
import YesMetaZFC.SetTheory.Ideal.ClubIntersection

/-! # 4.31 的有界闭点和真实历史截取

遗漏点函数在正则不可数 Ω 上的非零极限闭点形成闭无界集。选出
一个闭点后，实际限制三张历史图到 ν + 2，再应用厚壳遗漏证明。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private theoremₛ js_gap_successor_below_l (zf : M.Models ZF)
    {Ω c : M.Domain} (limit : M.IsLimitOrdinal Ω) (cΩ : M.mem c Ω) :
    ∃ v, M.mem v Ω ∧ M.SuccessorOf v c := by
  let kp := ZF.modelsKP zf
  obtainₛ s, succ := ⟪succₛ(c)⟫ via zf
  obtain_dep ⟨k, kΩ, ck⟩ := limit.2.2 c cΩ
  refine ⟨s, ?_, succ⟩
  exact ordinal_down_l kp (KP.successor_isOrdinal kp (limit.1.mem cΩ) succ) limit.1
    (fun x hx => ((succ x).mp hx).elim ((limit.1.mem kΩ).transitive c ck x)
      (fun h => (zf.1.eq_of_same_members x c h).symm ▸ ck)) kΩ

private theoremₛ js_thick_gap_graph_restrict_l (kp : M.Models KP)
    {graph length bound target : M.Domain}
    (hLength : M.IsOrdinal length) (hGraph : Fn0_d length target graph)
    (hBoundLength : bound = length ∨ M.mem bound length) :
    ∃ restricted, Fn0_d bound target restricted ∧
      ∀ i x, Rd_entry_d i x restricted ↔ M.mem i bound ∧ Rd_entry_d i x graph := by
  obtain_dep ⟨restricted, cut⟩ := res0_exists_l kp graph bound target
  have restrict := res0_restriction_l kp hGraph cut
  have contained : M.MemberSubset bound length := hBoundLength.elim
    (fun equality i hi => equality ▸ hi) (hLength.transitive bound)
  exact ⟨restricted, fn0_of_function_l kp
    (restrict.isSetFunctionFromTo (fn0_function_l kp hGraph) contained), restrict.2⟩

/-- 三张历史图同步限制；所有历史不变量均从原图行读回。 -/
theoremₛ js_thick_gap_history_restrict_l
    {ω Ω δ τ X allowed T K Q g length bound seedFamily hullFamily gapFamily
      G H B : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hBound : M.IsOrdinal bound)
    (hBoundLength : bound = length ∨ M.mem bound length) :
    ∃ G' H' B', Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g bound
        seedFamily hullFamily gapFamily G' H' B' ∧
      (∀ i x, Rd_entry_d i x G' ↔ M.mem i bound ∧ Rd_entry_d i x G) ∧
      (∀ i x, Rd_entry_d i x H' ↔ M.mem i bound ∧ Rd_entry_d i x H) ∧
      (∀ i x, Rd_entry_d i x B' ↔ M.mem i bound ∧ Rd_entry_d i x B) := by
  obtain_dep ⟨G', hG', readG⟩ := js_thick_gap_graph_restrict_l (ZF.modelsKP (ZFC.models_zf_l V)) history.lengthOrdinal
    history.seeds hBoundLength
  obtain_dep ⟨H', hH', readH⟩ := js_thick_gap_graph_restrict_l (ZF.modelsKP (ZFC.models_zf_l V)) history.lengthOrdinal
    history.hulls hBoundLength
  obtain_dep ⟨B', hB', readB⟩ := js_thick_gap_graph_restrict_l (ZF.modelsKP (ZFC.models_zf_l V)) history.lengthOrdinal
    history.gaps hBoundLength
  refine ⟨G', H', B', ?_, readG, readH, readB⟩
  refine {
    lengthOrdinal := hBound
    seeds := hG'
    hulls := hH'
    gaps := hB'
    strong := ?_
    oldHulls := ?_
    firstGaps := ?_
    increasing := ?_
    cofinal := history.cofinal }
  · intro i A row
    exact history.strong i A ((readG i A).mp row).2
  · intro i A J rowA rowJ
    exact history.oldHulls i A J ((readG i A).mp rowA).2 ((readH i J).mp rowJ).2
  · intro i J b rowJ rowB
    exact history.firstGaps i J b ((readH i J).mp rowJ).2 ((readB i b).mp rowB).2
  · intro i j b c hij rowB rowC
    exact history.increasing i j b c hij ((readB i b).mp rowB).2 ((readB j c).mp rowC).2

/-- 从真实遗漏图生产有界极限闭合点，并把限制后的历史交给既有消费者。 -/
theoremₛ js_thick_gap_closure_point_production_l
    {ω Ω δ τ X allowed T D K Q g length seedFamily hullFamily gapFamily
      G H B U zero b₀ : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω)
    (hcfΩ : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω Ω) (ωΩ : M.mem ω Ω)
    (Ωlength : Ω = length ∨ M.mem Ω length)
    (δX : M.MemberSubset δ X) (ΩX : M.MemberSubset Ω X)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (decreasing : ∀ ξ η Aξ Aη, M.mem ξ η →
      Rd_entry_d ξ Aξ G → Rd_entry_d η Aη G → M.MemberSubset Aη Aξ)
    (finiteNormalForm :
      ∀ ν ν₁ ν₂, M.IsLimitOrdinal ν → M.SuccessorOf ν₁ ν → M.SuccessorOf ν₂ ν₁ →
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
      ∀ ν ν₁ ν₂, M.IsLimitOrdinal ν → M.SuccessorOf ν₁ ν → M.SuccessorOf ν₂ ν₁ →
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
    ∃ ν ν₁ ν₂ G' H' B' A seed hull,
      M.mem ν Ω ∧ M.IsLimitOrdinal ν ∧
      M.SuccessorOf ν₁ ν ∧ M.SuccessorOf ν₂ ν₁ ∧
      Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g ν₂
        seedFamily hullFamily gapFamily G' H' B' ∧
      Rd_entry_d ν₁ A G' ∧ Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A ∧
      (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull ∧ ¬ M.mem ν hull := by
  have regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω := hcfΩ
  have hΩlim := regular.isLimitOrdinal
  obtain_dep ⟨Dgap, gapFn, gapRead⟩ := js_thick_gap_graph_restrict_l (ZF.modelsKP (ZFC.models_zf_l V)) history.lengthOrdinal
    history.gaps Ωlength
  have gapBound : Fn0_d Ω Ω Dgap := gapFn.retarget_l (by
    intro i b ib
    have ibOriginal := ((gapRead i b).mp ib).2
    have iLength := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.gaps).input_mem_of_pairMember ibOriginal
    obtain_dep ⟨J, _, hJ⟩ := history.hulls.2.1 i iLength
    exact (history.firstGaps i J b hJ ibOriginal).1)
  obtain_dep ⟨C, club, spec⟩ := oc_fn_club_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω ωΩ regular gapBound
  obtain_dep ⟨ν, νC, ων⟩ := club.2 ω ωΩ
  obtain ⟨νΩ, νLimit, closure⟩ := (spec ν).mp νC
  have zeroω : M.mem zero ω := by
    obtain_dep ⟨z, empty, hz⟩ := hω.1.1
    have eq := (ZFC.models_zf_l V).1.eq_of_same_members z zero
      (fun x => ⟨fun hx => (empty x hx).elim, fun hx => (zeroEmpty x hx).elim⟩)
    exact eq ▸ hz
  have zeroν : M.mem zero ν := νLimit.1.transitive ω ων zero zeroω
  have closed : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν :=
    fun ξ b hξ hb => closure ξ b hξ ((gapRead ξ b).mpr
      ⟨hΩ.transitive ν νΩ ξ hξ, hb⟩)
  obtain_dep ⟨ν₁, ν₁Ω, hν₁⟩ := js_gap_successor_below_l (ZFC.models_zf_l V) hΩlim νΩ
  obtain_dep ⟨ν₂, ν₂Ω, hν₂⟩ := js_gap_successor_below_l (ZFC.models_zf_l V) hΩlim ν₁Ω
  have hν₁Ordinal : M.IsOrdinal ν₁ := hΩ.mem ν₁Ω
  have hν₂Ordinal : M.IsOrdinal ν₂ := hΩ.mem ν₂Ω
  have νν₁ : M.mem ν ν₁ := hν₁.predecessor_mem
  have ν₁ν₂ : M.mem ν₁ ν₂ := hν₂.predecessor_mem
  have zeroν₂ : M.mem zero ν₂ := hν₂Ordinal.transitive ν₁ ν₁ν₂ zero
    (hν₁Ordinal.transitive ν νν₁ zero zeroν)
  have ν₂length : ν₂ = length ∨ M.mem ν₂ length := Ωlength.elim (fun e => Or.inr ((e ▸ ν₂Ω : M.mem ν₂ length)))
    (fun h => Or.inr (history.lengthOrdinal.transitive Ω h ν₂ ν₂Ω))
  obtain_dep ⟨G', H', B', history', readG, readH, readB⟩ :=
    js_thick_gap_history_restrict_l V history hν₂Ordinal ν₂length
  have zeroRow' : Rd_entry_d zero b₀ B' := (readB zero b₀).mpr ⟨zeroν₂, zeroRow⟩
  have closed' : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B' → M.mem b ν := by
    intro ξ b hξ hb
    exact closed ξ b hξ ((readB ξ b).mp hb).2
  have decreasing' : ∀ ξ η Aξ Aη, M.mem ξ η →
      Rd_entry_d ξ Aξ G' → Rd_entry_d η Aη G' → M.MemberSubset Aη Aξ := by
    intro ξ η Aξ Aη hξη hAξ hAη
    exact decreasing ξ η Aξ Aη hξη ((readG ξ Aξ).mp hAξ).2 ((readG η Aη).mp hAη).2
  have finiteNormalForm' :
      ∀ A seed hull,
        Rd_entry_d ν₁ A G' →
        (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull →
        M.mem ν hull →
        ∃ c d term,
          M.mem c ν ∧
            (∃ n, M.mem n ω ∧ Fn0_d n A d) ∧
            Js_gap_term_value_d V ω T K term c d ν := by
    intro A seed hull hA hseed hhull hνhull
    exact finiteNormalForm ν ν₁ ν₂ νLimit hν₁ hν₂ A seed hull
      ((readG ν₁ A).mp hA).2 hseed hhull hνhull
  have skolemWitness' :
      ∀ A J b c d term ξ Aξ Jξ bξ,
        Rd_entry_d ν₁ A G' →
        Rd_entry_d ν₁ J H' →
        Rd_entry_d ν₁ b B' →
        M.mem c ν →
        (∃ n, M.mem n ω ∧ Fn0_d n A d) →
        Js_gap_term_value_d V ω T K term c d ν →
        M.mem ξ ν →
        Rd_entry_d ξ Aξ G' →
        Rd_entry_d ξ Jξ H' →
        Rd_entry_d ξ bξ B' →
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
            Js_gap_term_value_d V ω T K term e d y := by
    intro A J b c d term ξ Aξ Jξ bξ hA hJ hb hcν finite termAt hξν hAξ hJξ hbξ
      nextHull oldHull seedDecrease hullDecrease hbξν hcBelow hνb hbξJξ hbJξ paramsOld
    exact skolemWitness ν ν₁ ν₂ νLimit hν₁ hν₂ A J b c d term ξ Aξ Jξ bξ
      ((readG ν₁ A).mp hA).2 ((readH ν₁ J).mp hJ).2 ((readB ν₁ b).mp hb).2
      hcν finite termAt hξν ((readG ξ Aξ).mp hAξ).2 ((readH ξ Jξ).mp hJξ).2
      ((readB ξ bξ).mp hbξ).2 nextHull oldHull seedDecrease hullDecrease hbξν hcBelow
      hνb hbξJξ hbJξ paramsOld
  obtain_dep ⟨A, seed, hull, hA, hStrong, hseed, hhull, hmiss⟩ :=
    js_thick_gap_closure_point_not_mem_of_closed_l V history' hω hΩ νLimit
    hν₁Ordinal hν₁ hν₂ δX ΩX νΩ graph thickSpec defSpec zeroEmpty zeroRow'
    defBelowZeroGap closed' decreasing' finiteNormalForm' skolemWitness'
  exact ⟨ν, ν₁, ν₂, G', H', B', A, seed, hull, νΩ, νLimit, hν₁, hν₂,
    history', hA, hStrong, hseed, hhull, hmiss⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
