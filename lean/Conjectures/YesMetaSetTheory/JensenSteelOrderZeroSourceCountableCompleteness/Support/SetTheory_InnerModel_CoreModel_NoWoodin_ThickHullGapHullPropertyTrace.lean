import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapClosurePointProduction
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickClubCofinality

/-! # 4.31 的共尾度 `τ⁺` 壳迹

先把遗漏图在正则 `Ω` 上的闭点 club 与调用方提供的壳性质 club 相交，再取共尾度
`τ⁺` 切片。每个切片点实际限制三张历史图，并供给一个强厚后种子及其最小壳；
唯一性给出以该壳为值的对齐图。实际移位图以原后继行为值，
使当前种子和后继种子的遗漏分别来自 Mitchell 的闭点论证和壳单调性。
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

private theoremₛ js_gap_graph_restrict_l (kp : M.Models KP)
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

section TracePredicate

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Js_gap_hull_trace_d / js_gap_hull_trace_m[𝒞]
    (ω δ τ X allowed T K G ν hull) in M using I :=
  ⟪∃ ν₁ A seed,
      Formula.satisfies_isSuccessor_iff(ν₁, ν) ∧
      rd_entry0_sat_l(ν₁, A, G) ∧
      Js_strong_thick_d(δ, τ, allowed, A) ∧
      (∀ x, x ∈ seed ↔ x ∈ ν ∨ x ∈ A) ∧
      Fc_hull_d(ω, X, T, K, seed, hull) ∧
      ¬ ν ∈ hull⟫

end TracePredicate


/-- 任一遗漏图闭点都实际供给 `ν₁ = ν + 1` 处的后种子、限制历史和不含 `ν` 的壳。 -/
theoremₛ js_thick_gap_hull_at_closed_point_l
    {ω Ω δ τ X allowed T D K Q g length seedFamily hullFamily gapFamily
      G H B U zero b₀ ν : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (hΩlim : M.IsLimitOrdinal Ω)
    (hν : M.IsLimitOrdinal ν) (νΩ : M.mem ν Ω)
    (Ωlength : Ω = length ∨ M.mem Ω length)
    (δX : M.MemberSubset δ X) (ΩX : M.MemberSubset Ω X)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (closed : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν)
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
    ∃ ν₁ ν₂ G' H' B' A seed hull,
      M.SuccessorOf ν₁ ν ∧ M.SuccessorOf ν₂ ν₁ ∧
      Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g ν₂
        seedFamily hullFamily gapFamily G' H' B' ∧
      (∀ i x, Rd_entry_d i x G' ↔ M.mem i ν₂ ∧ Rd_entry_d i x G) ∧
      (∀ i x, Rd_entry_d i x H' ↔ M.mem i ν₂ ∧ Rd_entry_d i x H) ∧
      (∀ i x, Rd_entry_d i x B' ↔ M.mem i ν₂ ∧ Rd_entry_d i x B) ∧
      Rd_entry_d ν₁ A G' ∧ Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A ∧
      (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull ∧ ¬ M.mem ν hull := by
  obtain_dep ⟨ν₁, ν₁Ω, hν₁⟩ := js_gap_successor_below_l (ZFC.models_zf_l V) hΩlim νΩ
  obtain_dep ⟨ν₂, ν₂Ω, hν₂⟩ := js_gap_successor_below_l (ZFC.models_zf_l V) hΩlim ν₁Ω
  have hν₁Ordinal : M.IsOrdinal ν₁ := hΩ.mem ν₁Ω
  have hν₂Ordinal : M.IsOrdinal ν₂ := hΩ.mem ν₂Ω
  have νν₁ : M.mem ν ν₁ := hν₁.predecessor_mem
  have ν₁ν₂ : M.mem ν₁ ν₂ := hν₂.predecessor_mem
  have zeroOrdinal : M.IsOrdinal zero := Structure.IsOrdinal.of_no_members zeroEmpty
  have zeroν : M.mem zero ν := by
    obtain_dep ⟨β, βν⟩ := hν.2.1
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) zeroOrdinal (hν.1.mem βν) with eq | zeroβ | βzero
    · exact eq ▸ βν
    · exact hν.1.transitive β βν zero zeroβ
    · exact (zeroEmpty β βzero).elim
  have zeroν₂ : M.mem zero ν₂ := hν₂Ordinal.transitive ν₁ ν₁ν₂ zero
    (hν₁Ordinal.transitive ν νν₁ zero zeroν)
  have ν₂length : ν₂ = length ∨ M.mem ν₂ length := Ωlength.elim
    (fun equality => Or.inr (equality ▸ ν₂Ω))
    (fun hΩlength => Or.inr (history.lengthOrdinal.transitive Ω hΩlength ν₂ ν₂Ω))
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
    exact finiteNormalForm ν ν₁ ν₂ hν hν₁ hν₂ A seed hull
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
    exact skolemWitness ν ν₁ ν₂ hν hν₁ hν₂ A J b c d term ξ Aξ Jξ bξ
      ((readG ν₁ A).mp hA).2 ((readH ν₁ J).mp hJ).2 ((readB ν₁ b).mp hb).2
      hcν finite termAt hξν ((readG ξ Aξ).mp hAξ).2 ((readH ξ Jξ).mp hJξ).2
      ((readB ξ bξ).mp hbξ).2 nextHull oldHull seedDecrease hullDecrease hbξν hcBelow
      hνb hbξJξ hbJξ paramsOld
  obtain_dep ⟨A, seed, hull, hA, hStrong, hseed, hhull, hmiss⟩ :=
    js_thick_gap_closure_point_not_mem_of_closed_l V history' hω hΩ hν hν₁Ordinal
      hν₁ hν₂ δX ΩX νΩ graph thickSpec defSpec zeroEmpty zeroRow' defBelowZeroGap
      closed' decreasing' finiteNormalForm' skolemWitness'
  exact ⟨ν₁, ν₂, G', H', B', A, seed, hull, hν₁, hν₂, history',
    readG, readH, readB, hA, hStrong, hseed, hhull, hmiss⟩

/-- 共尾度 `τ⁺` 的遗漏闭合点与纸上壳性质之交，以及逐点供给实际厚壳的对齐图。

`HullPropertyAt` 是调用方对 Lemma 4.27 壳性质的形式化；本定理不把它从现有
构造中推导出来。返回图的每一行还保留 `ν + 1` 处的原种子行，供后续坍塌嵌入使用。
-/
theoremₛ js_thick_gap_hull_property_trace_l
    {ω Ω δ τ τPlus X allowed T D K Q g length seedFamily hullFamily gapFamily
      G H B U zero b₀ : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hcfΩ : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω Ω) (ωΩ : M.mem ω Ω)
    (Ωlength : Ω = length ∨ M.mem Ω length)
    (hτPlus : M.SuccessorOf τPlus τ)
    (regularPlus : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τPlus) (τPlusΩ : M.mem τPlus Ω)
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
            Js_gap_term_value_d V ω T K term e d y)
    (HullPropertyAt : M.Domain → Prop) (hullSet : M.Domain)
    (hullSpec : ∀ ν, M.mem ν hullSet ↔ M.mem ν Ω ∧ HullPropertyAt ν)
    (hullClub : Oc_club_d Ω hullSet) :
    ∃ C P Trace Gshift,
      M.IsPowerSetOf P X ∧
      (∀ ν, M.mem ν C ↔
        M.mem ν Ω ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τPlus ν ∧ M.IsLimitOrdinal ν ∧
        (∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν) ∧
        HullPropertyAt ν) ∧
      Oc_unbounded_d Ω C ∧
      (∀ ν, M.mem ν Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τPlus ν → Oc_acc_d C ν → M.mem ν C) ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Trace C P ∧ Fn0_d C P Trace ∧
      (∀ ν hull, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν hull Trace ↔
        M.mem ν C ∧ Js_gap_hull_trace_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω δ τ X allowed T K G ν hull) ∧
      Fn0_d Ω seedFamily Gshift ∧
      (∀ i A, Rd_entry_d i A Gshift ↔
        M.mem i Ω ∧ ∃ j, M.SuccessorOf j i ∧ Rd_entry_d j A G) ∧
      (∀ ν, M.mem ν C → ∃ ν₁ A seed hull,
        M.SuccessorOf ν₁ ν ∧ Rd_entry_d ν₁ A G ∧ Rd_entry_d ν A Gshift ∧
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν hull Trace ∧ Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A ∧
        (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) ∧
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull ∧ ¬ M.mem ν hull) ∧
      (∀ ν, M.mem ν C → ∀ ν₁ A, M.SuccessorOf ν₁ ν → Rd_entry_d ν₁ A Gshift →
        ∃ seed hull, (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) ∧
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull ∧ ¬ M.mem ν hull) := by
  have regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω := hcfΩ
  have hΩlim : M.IsLimitOrdinal Ω := regularΩ.isLimitOrdinal
  have hΩ : M.IsOrdinal Ω := hΩlim.1
  obtain_dep ⟨Dgap, gapFn, gapRead⟩ := js_gap_graph_restrict_l (ZF.modelsKP (ZFC.models_zf_l V)) history.lengthOrdinal
    history.gaps Ωlength
  have gapBound : Fn0_d Ω Ω Dgap := gapFn.retarget_l (by
    intro i b ib
    have ibOriginal := ((gapRead i b).mp ib).2
    have iLength := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.gaps).input_mem_of_pairMember ibOriginal
    obtain_dep ⟨J, _, hJ⟩ := history.hulls.2.1 i iLength
    exact (history.firstGaps i J b hJ ibOriginal).1)
  obtain_dep ⟨Closure, clubClosure, specClosure⟩ :=
    oc_fn_club_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω ωΩ regularΩ gapBound
  obtain_dep ⟨GapHull, clubGapHull, specGapHull⟩ :=
    oc_inter_club_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω ωΩ regularΩ clubClosure hullClub
  obtain_dep ⟨C, specC, unboundedC, closedC⟩ :=
    tau_club_cofinality_trace_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hcfΩ regularPlus τPlusΩ clubGapHull
  have specC' : ∀ ν, M.mem ν C ↔
      M.mem ν Ω ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τPlus ν ∧ M.IsLimitOrdinal ν ∧
      (∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν) ∧
      HullPropertyAt ν := by
    intro ν
    constructor
    · intro hν
      have hslice := (specC ν).mp hν
      have hgapHull := (specGapHull ν).mp hslice.1
      have hclosure := (specClosure ν).mp hgapHull.1
      have hhull := (hullSpec ν).mp hgapHull.2
      refine ⟨hclosure.1, hslice.2, hclosure.2.1, ?_, hhull.2⟩
      intro ξ b hξ hb
      apply hclosure.2.2 ξ b hξ
      exact (gapRead ξ b).mpr ⟨regularΩ.isCardinal.1.transitive ν hclosure.1 ξ hξ, hb⟩
    · rintro ⟨νΩ, νcf, νLimit, νClosed, νHull⟩
      apply (specC ν).mpr
      refine ⟨(specGapHull ν).mpr ⟨(specClosure ν).mpr ⟨νΩ, νLimit, ?_⟩,
        (hullSpec ν).mpr ⟨νΩ, νHull⟩⟩, νcf⟩
      intro ξ b hξ hb
      exact νClosed ξ b hξ ((gapRead ξ b).mp hb).2
  have succUnique j k i (hj : M.SuccessorOf j i) (hk : M.SuccessorOf k i) :
      j = k := V.1.eq_of_same_members j k (fun x => (hj x).trans (hk x).symm)
  have toLength i (hi : M.mem i Ω) : M.mem i length := Ωlength.elim
    (fun eq => eq ▸ hi) (fun h => history.lengthOrdinal.transitive Ω h i hi)
  obtainₛ Gshift, shiftFn, shiftRead :=
    ⟪i ∈ Ω ↦ A ∈ seedFamily | ∃ j, Formula.satisfies_isSuccessor_iff(j, i) ∧
      rd_entry0_sat_l(j, A, G)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro i hi
    obtain_dep ⟨j, hjΩ, hj⟩ := js_gap_successor_below_l (ZFC.models_zf_l V) hΩlim hi
    obtain_dep ⟨A, hA, hrow⟩ := history.seeds.2.1 j (toLength j hjΩ)
    exact ⟨A, j, hj, hrow⟩
  case unique =>
    intro i _i A A' hA hA'
    obtain_dep ⟨j, hj, hrow⟩ := hA
    obtain_dep ⟨j', hj', hrow'⟩ := hA'
    have same : j = j' := succUnique j j' i hj hj'
    exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.seeds).1.2 j A A' hrow (same.symm ▸ hrow')
  case bound =>
    intro i A _hi h
    obtain_dep ⟨j, _, hrow⟩ := h
    exact (history.seeds.bound_l hrow).2
  obtainₛ P, hP := ⟪𝒫(X)⟫
  have point : ∀ ν, M.mem ν C → ∃ ν₁ A seed hull,
      M.SuccessorOf ν₁ ν ∧ Rd_entry_d ν₁ A G ∧
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A ∧
      (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull ∧ ¬ M.mem ν hull ∧ M.mem hull P := by
    intro ν hν
    have hdata := (specC' ν).mp hν
    obtain_dep ⟨ν₁, _ν₂, _G', _H', _B', A, seed, hull, hν₁, _hν₂, _history',
      readG, _readH, _readB, hA, hStrong, hseed, hhull, hmiss⟩ :=
      js_thick_gap_hull_at_closed_point_l V history hω hΩ hΩlim hdata.2.2.1 hdata.1 Ωlength
        δX ΩX graph thickSpec defSpec zeroEmpty zeroRow defBelowZeroGap hdata.2.2.2.1
        decreasing finiteNormalForm skolemWitness
    exact ⟨ν₁, A, seed, hull, hν₁, ((readG ν₁ A).mp hA).2, hStrong, hseed, hhull, hmiss,
      (hP hull).mpr hhull.2.1⟩
  obtainₛ Trace, traceFn, traceRead :=
    ⟪ν ∈ C ↦ hull ∈ P | Js_gap_hull_trace_d(ω, δ, τ, X, allowed, T, K, G, ν, hull)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro ν hν
    obtain_dep ⟨ν₁, A, seed, hull, hν₁, hrow, hstrong, hseed, hhull, hmiss, hp⟩ := point ν hν
    exact ⟨hull, ν₁, A, seed, hν₁, hrow, hstrong, hseed, hhull, hmiss⟩
  case unique =>
    intro ν _ν hull hull' h h'
    obtain_dep ⟨ν₁, A, seed, hν₁, hrow, _hstrong, hseed, hhull, _hmiss⟩ := h
    obtain_dep ⟨ν₁', A', seed', hν₁', hrow', _hstrong', hseed', hhull', _hmiss'⟩ := h'
    have same : ν₁ = ν₁' := succUnique ν₁ ν₁' ν hν₁ hν₁'
    have sameA : A = A' :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.seeds).1.2 ν₁ A A' hrow (same.symm ▸ hrow')
    have sameSeed : seed = seed' := V.1.eq_of_same_members seed seed' fun x =>
      (hseed x).trans (sameA.symm ▸ (hseed' x).symm)
    exact fc_hull_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V.1 hhull (sameSeed.symm ▸ hhull')
  case bound =>
    intro ν hull _hν h
    obtain_dep ⟨_, _, _, _, _, _, _, hhull, _⟩ := h
    exact (hP hull).mpr hhull.2.1
  have current ν (hν : M.mem ν C) : ∃ ν₁ A seed hull,
      M.SuccessorOf ν₁ ν ∧ Rd_entry_d ν₁ A G ∧ Rd_entry_d ν A Gshift ∧
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν hull Trace ∧ Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A ∧
      (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull ∧ ¬ M.mem ν hull := by
    obtain_dep ⟨ν₁, A, seed, hull, hν₁, hrow, hstrong, hseed, hhull, hmiss, hp⟩ := point ν hν
    have νΩ := ((specC' ν).mp hν).1
    exact ⟨ν₁, A, seed, hull, hν₁, hrow, (shiftRead ν A).mpr ⟨νΩ, ν₁, hν₁, hrow⟩,
      (traceRead ν hull).mpr ⟨hν, ν₁, A, seed, hν₁, hrow, hstrong, hseed, hhull, hmiss⟩,
      hstrong, hseed, hhull, hmiss⟩
  refine ⟨C, P, Trace, Gshift, hP, specC', unboundedC, closedC, traceFn,
    fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) traceFn, traceRead, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) shiftFn, shiftRead, current, ?_⟩
  intro ν hν ν₁ A hν₁ hA
  obtain_dep ⟨ν₁', A₀, seed₀, hull₀, hν₁', row₀, _, _, _, read₀, hullCert₀, miss₀⟩ :=
    current ν hν
  have eq : ν₁' = ν₁ := succUnique ν₁' ν₁ ν hν₁' hν₁
  obtain_dep ⟨_, ν₂, hν₂, rowA⟩ := (shiftRead ν₁ A).mp hA
  have subA : M.MemberSubset A A₀ :=
    decreasing ν₁ ν₂ A₀ A hν₂.predecessor_mem (eq ▸ row₀) rowA
  have νX : M.MemberSubset ν X :=
    fun x hx => ΩX x (hΩ.transitive ν ((specC' ν).mp hν).1 x hx)
  have AX : M.MemberSubset A X := fun x hx => δX x ((history.strong ν₂ A rowA).1.1 x hx)
  obtainₛ seed, read := ⟪x ∈ X | x ∈ ν ∨ x ∈ A⟫
  have seedRead x : M.mem x seed ↔ M.mem x ν ∨ M.mem x A :=
    (read x).trans ⟨And.right, fun hh => ⟨hh.elim (νX x) (AX x), hh⟩⟩
  have seedX : M.MemberSubset seed X := fun x hx => ((read x).mp hx).1
  obtain_dep ⟨_, _, hull, _, _, _, _, _, hullCert⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω (T := T) graph seedX
  have seedSub : M.MemberSubset seed hull₀ := fun x hx => hullCert₀.1 x <|
    (read₀ x).mpr (((seedRead x).mp hx).imp id (subA x))
  have hullSub : M.MemberSubset hull hull₀ :=
    hullCert.2.2.2 hull₀ seedSub hullCert₀.2.2.1
  exact ⟨seed, hull, seedRead, hullCert, fun hx => miss₀ (hullSub ν hx)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
