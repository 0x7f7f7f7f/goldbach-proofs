import Conjectures.YesMetaSetTheory.JensenSteelUltrapowerCofinalityBound.DerivedFinitePowerBound
import Conjectures.YesMetaSetTheory.JensenSteelReflectedUltrapowerCardinalBound.RelativeUltrapowerFromReflection

/-! # Claim 5.12 的派生测度完备性与原分支连续性

反射壳的定长闭性把实际测度一列送回源，同一个有限支撑的派生测度因
初等性包含其原交。无界代表沿背景共尾列产生严格尾集；共同点与尾集的
空交矛盾。原迭代腿给出背景共尾数。实际限制行把尾集从超幂使用的
测度分量搬回原派生分量，交集在原派生分量中取。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从实际派生测度行取得同一个分量的 ν 完备性。结论是实际交属于该分量，
    且交的成员恰为底集中同时属于整列每个测试集的对象。 -/
theoremₛ js_derived_component_nu_complete_l
    {ω μ μ' K X R N V A B π κ κ' L slots F ν n a D U T : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (πμ : Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ')
    (slotV : M.MemberSubset slots V) (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) π μ L slots F)
    (rud : Rd_closed_d N) (closed : Ec_closed_d ν N) (νκ : M.mem ν κ)
    (agree : Ea_subset_d ω μ X N)
    (hn : M.mem n ω) (ha : Fn0_d n L a) (space : Ep_space_d μ n D)
    (aU : Rd_entry_d a U F) (family : Fn0_d ν U T) :
    ∃ C, M.mem C U ∧
      ∀ x, M.mem x C ↔ M.mem x D ∧ ∀ i S, Rd_entry_d i S T → M.mem x S := by
  obtain ⟨aSlot, m, E, hm, hE, measure⟩ := (derived.2.2 a U).mp aU
  have sameLength := hm.domain_eq_l Z.1 ha
  subst m
  have sameSpace := Z.1.eq_of_same_members E D (fun s => (hE s).trans (space s).symm)
  subst E
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain ⟨_, _, _, _, _, _, hj⟩ := emb
    exact hj.1.1
  have DX := source.space_mem_l Z hn space
  have DN := agree n D D hn space (fun _ h => h) DX
  obtain ⟨D', _, DD'⟩ := map.2.2 D DN
  have ωκ := ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb Ntrans Vtrans crit
  have nκ := crit.ordinal.transitive ω ωκ n hn
  have seed := es_seed_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb Ntrans Vtrans (crit.fixed n nκ) πμ DD'
    space supports (slotV a aSlot) ha
  obtain ⟨C, _, _, _, _, measured, read⟩ :=
    js_derived_intersection_l Z source.omega Ntrans Vtrans emb rud closed
      (crit.fixed ν νκ) (fun i hi => crit.fixed i (crit.ordinal.transitive ν νκ i hi))
      DD' seed measure family
  exact ⟨C, measured, read⟩

/-- 实际源中的分离给出每个严格尾集的容许性；有限幂子集包含把它送回
    原相对超滤的底集代数。 -/
private theoremₛ js_source_value_tail_admissible_l
    {ω μ K X R n D P γ f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (field : FilterZF.Source_d X D P)
    (hn : M.mem n ω) (space : Ep_space_d μ n D)
    (γX : M.mem γ X) (hf : M.mem f X) :
    ∀ b, M.mem b γ → ∃ T, M.mem T P ∧ Js_value_tail_d D γ f b T := by
  intro b hb
  let φ : UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2)
      (.conj (rd_entry0_m (.bound 1) .newest (.bound 2)) (.mem (.bound 4) .newest)) }
  let ρ : Env M 3 := ⟨fun i => [f, γ, b].get i, fun _ => b⟩
  have read x : φ.denote ρ x ↔ ∃ y, M.mem y γ ∧ Rd_entry_d x y f ∧ M.mem b y := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_mem_iff]
    rfl
  obtain ⟨c, code⟩ := source.code
  obtain ⟨T, TX, t⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive code source.theory
    φ (by
      simp only [schema_read, φ]
      exact .existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)))
    ρ (Fin.cases hf (Fin.cases γX (Fin.cases (source.transitive γ γX b hb)
      (fun i => Fin.elim0 i)))) (source.space_mem_l Z hn space)
  have sub : M.MemberSubset T D := fun x hx => ((t x).mp hx).1
  exact ⟨T, (field T).mpr ⟨TX, sub⟩,
    fun x => (t x).trans (and_congr_right fun _ => read x)⟩

/-- 无正集界的代表在每条实际背景共尾列上产生严格尾集。尾集属于同一个
    相对超滤，且任何共同点都会给出严格大于自身的序数。 -/
private theoremₛ js_derived_unbounded_tail_tests_l
    {D P U ν γ f : M.Domain}
    (ultra : FilterZF.Rel_ultra_d (ℳ := M) D P U)
    (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ) (fn : Fn0_d D γ f)
    (admissible : ∀ b, M.mem b γ → ∃ A, M.mem A P ∧ Js_value_tail_d D γ f b A)
    (noBound : ¬ (∃ b, M.mem b γ ∧ ∃ C, M.mem C U ∧
      ∀ x y, M.mem x C → Rd_entry_d x y f → M.mem y b)) :
    ∃ s T, M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s ν γ ∧ Fn0_d ν U T ∧
      (∀ i b, M.mem i ν → M.mem b γ → Rd_entry_d i b s →
        ∃ A, Rd_entry_d i A T ∧ Js_value_tail_d D γ f b A) ∧
      ∀ x, M.mem x D → (∀ i A, Rd_entry_d i A T → M.mem x A) → False := by
  obtain ⟨s, seq⟩ := cf.hasCofinalSequence
  have sequence := seq.isSetFunctionFromTo
  have measured i (hi : M.mem i ν) : ∃ A, M.mem A U ∧
      ∃ b, M.mem b γ ∧ Rd_entry_d i b s ∧ Js_value_tail_d D γ f b A := by
    obtain ⟨b, hb, ib⟩ := sequence.2.2 i hi
    obtain ⟨A, hA, tail⟩ := admissible b hb
    refine ⟨A, ?_, b, hb, ib, tail⟩
    obtain ⟨C, hC, complement⟩ := ultra.field.diff A hA
    rcases ultra.decides A C hA hC complement with inU | cinU
    · exact inU
    · exfalso
      obtain ⟨c, hc, bc⟩ := seq.isLimitOrdinal.2.2 b hb
      refine noBound ⟨c, hc, C, cinU, fun x y hx xy => ?_⟩
      obtain ⟨xD, outside⟩ := (complement x).mp hx
      have hy := (fn.bound_l xy).2
      rcases seq.isLimitOrdinal.1.compare_eq_l Z.1 hy hb with yb | yb | by'
      · exact yb.symm ▸ bc
      · exact (seq.isLimitOrdinal.1.mem hc).transitive b bc y yb
      · exact (outside ((tail x).mpr ⟨xD, y, hy, xy, by'⟩)).elim
  have unique i A B
      (left : ∃ b, M.mem b γ ∧ Rd_entry_d i b s ∧ Js_value_tail_d D γ f b A)
      (right : ∃ b, M.mem b γ ∧ Rd_entry_d i b s ∧ Js_value_tail_d D γ f b B) :
      A = B := by
    obtain ⟨b, _, ib, hA⟩ := left
    obtain ⟨c, _, ic, hB⟩ := right
    have eq := sequence.1.2 i b c ib ic
    subst c
    exact Z.1.eq_of_same_members A B (fun x => (hA x).trans (hB x).symm)
  obtainₛ T, graph, read := ⟪i ∈ ν ↦ A ∈ U |
    ∃ b ∈ γ, rd_entry0_sat_l(i, b, s) ∧ Js_value_tail_d(D, γ, f, b, A)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case bound =>
    intro i A hi tail
    obtain ⟨B, hB, cut⟩ := measured i hi
    exact (unique i A B tail cut).symm ▸ hB
  refine ⟨s, T, seq, fn0_of_function_l (ZF.modelsKP Z) graph, ?_, ?_⟩
  · intro i b _ _ ib
    obtain ⟨A, _, iA⟩ := graph.2.2 i (sequence.input_mem_of_pairMember ib)
    obtain ⟨_, c, _, ic, tail⟩ := (read i A).mp iA
    have same := sequence.1.2 i b c ib ic
    exact ⟨A, iA, same.symm ▸ tail⟩
  · intro x hx common
    obtain ⟨y, hy, xy⟩ := fn.2.1 x hx
    obtain ⟨R, range, union⟩ := seq.isLimit.2.2
    obtain ⟨b, hb, yb⟩ := (union y).mp hy
    obtain ⟨i, ib⟩ := (range b).mp hb
    obtain ⟨A, _, iA⟩ := graph.2.2 i (sequence.input_mem_of_pairMember ib)
    obtain ⟨_, c, _, ic, tail⟩ := (read i A).mp iA
    have eq := sequence.1.2 i b c ib ic
    subst c
    obtain ⟨_, z, _, xz, bz⟩ := (tail x).mp (common i A iA)
    have eq := (fn0_function_l (ZF.modelsKP Z) fn).1.2 x y z xy xz
    subst z
    exact KP.mem_irrefl_d (ZF.modelsKP Z) y ((seq.isLimitOrdinal.1.mem hy).transitive b bz y yb)

/-- 对实际限制族的间隙，严格尾集属于限制测度。逐项搬回原派生
    分量后，可以在那里取交。无需把该交重新放回施加源。 -/
theoremₛ js_relative_restricted_component_gap_l
    {ω μ μ' K X R N V A B π κ κ' L θ slots F G ν γ n a D U U₀ f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (πμ : Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ')
    (slotV : M.MemberSubset slots V) (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) π μ L slots F)
    (rud : Rd_closed_d N) (closed : Ec_closed_d ν N) (νκ : M.mem ν κ)
    (agree : Ea_subset_d ω μ X N) (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ)
    (original : Em_source_d ω μ L X F) (restricted : Em_source_d ω μ θ X G)
    (below : M.MemberSubset θ L) (aU₀ : Rd_entry_d a U₀ F) (aU : Rd_entry_d a U G)
    (trace : ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀)
    (fn : Fn0_d D γ f) (hn : M.mem n ω) (ha : Fn0_d n θ a)
    (space : Ep_space_d μ n D) (γX : M.mem γ X) (hf : M.mem f X)
    (noBound : ¬ (∃ b, M.mem b γ ∧ ∃ C, M.mem C U ∧
      ∀ x y, M.mem x C → Rd_entry_d x y f → M.mem y b)) : False := by
  have hD := source.space_mem_l Z hn space
  have restrictedComponent := restricted.at_l Z.1 aU ha space
  have rawComponent := original.at_l Z.1 aU₀ (ha.mono_target_l below) space
  obtain_dep ⟨c, code⟩ := source.code
  obtain_dep ⟨P, W, field, measure, readW⟩ := sc_source_ultrafilter_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega
    source.transitive code source.theory hD restrictedComponent
  have eq : W = U := Z.1.eq_of_same_members W U fun T => (readW T).trans
    ⟨And.right, fun hU => ⟨(field T).mpr ⟨((trace T).mp hU).1,
      restrictedComponent.base.bounds T hU⟩, hU⟩⟩
  subst W
  have admissible := js_source_value_tail_admissible_l Z source field hn space γX hf
  obtain_dep ⟨_, T, _, tests, _, empty⟩ :=
    js_derived_unbounded_tail_tests_l Z measure cf fn admissible noBound
  have originalTests : Fn0_d ν U₀ T :=
    tests.mono_target_l fun S hS => ((trace S).mp hS).2
  obtain_dep ⟨C, measured, readC⟩ := js_derived_component_nu_complete_l Z source
    Ntrans Vtrans emb crit πμ supports slotV derived rud closed νκ agree
    hn (ha.mono_target_l below) space aU₀ originalTests
  obtain_dep ⟨x, hx⟩ := rawComponent.proper C measured
  exact empty x ((readC x).mp hx).1 ((readC x).mp hx).2

/-- Claim 5.12 的 collapsing-weasel 分支。同一限制超幂的缺口产生实际
    测度行，原连续迭代腿提供背景共尾数，壳闭性只在出现缺口时使用。 -/
theoremₛ js_relative_hull_restricted_ultrapower_continuous_l
    {ω μ μ' K X R N V A B π H κ κ' L θ slots cutSlots F G ν γ Γ c d j σ
      W Rw cw i γw : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (wTrans : M.TransitiveSet W) (wCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) cw W Rw)
    (iteration : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cw c W X i) (wImage : Rd_entry_d γw γ i)
    (wCofinality : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γw)
    (continuous : ∀ b, M.mem b γ → ∃ a z, M.mem a γw ∧
      Rd_entry_d a z i ∧ M.mem b z)
    (nTrans : M.TransitiveSet N) (vTrans : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (hull : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H π)
    (hullInputs : M.mem ν σ → Ec_closed_d ν H ∧
      ∀ a, (a = ν ∨ M.mem a ν) → M.mem a H)
    (πμ : Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ')
    (slotV : M.MemberSubset slots V) (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) π μ L slots F)
    (rud : Rd_closed_d N) (oσ : M.IsOrdinal σ) (μσ : M.mem μ σ)
    (agree : Ea_subset_d ω μ X N) (original : Em_source_d ω μ L X F)
    (restricted : Em_source_d ω μ θ X G) (below : M.MemberSubset θ L)
    (rows : ∀ a U, Rd_entry_d a U G ↔ M.mem a cutSlots ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
      ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ G c d j) (image : Rd_entry_d γ Γ j) :
    ∃ T, M.IsCofinalSubset T Γ ∧
      ∀ y, M.mem y T ↔ ∃ b, M.mem b γ ∧ Rd_entry_d b y j := by
  obtain_dep ⟨s, seq⟩ := wCofinality.hasCofinalSequence
  have cf := (js_collapsing_iteration_ambient_cofinality_l Z source.omega wTrans
    source.transitive wCode sourceCode iteration wImage wCofinality seq continuous).1
  have certificate := actual
  obtain_dep ⟨X', R', Y, S, J, O, models, P, p, maps, rel, q, b, C, E, h, e,
    codeX, codeY, system, limit, raw, collapse, bij, he, hi, constants, hj, comp⟩ := certificate
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) codeX.1 sourceCode.1
  have γX := hj.1.1.input_mem_of_pairMember image
  have above x (hx : M.mem x Γ) : ∃ b y, M.mem b γ ∧ Rd_entry_d b y j ∧ M.mem x y := by
    apply Classical.byContradiction
    intro missing
    have gap b y (hb : M.mem b γ) (by' : Rd_entry_d b y j) (xy : M.mem x y) : False :=
      missing ⟨b, y, hb, by', xy⟩
    obtain_dep ⟨n, a, D, U, f, hn, ha, space, aU, fX, fn, cfLe, unbounded⟩ :=
      js_ultrapower_gap_finite_support_l Z source sourceCode restricted actual (oσ.mem μσ) cf image hx gap
    have low : M.mem ν σ := cfLe.elim (fun eq => eq.symm ▸ μσ) (oσ.transitive μ μσ ν)
    obtain_dep ⟨closedH, contains⟩ := hullInputs low
    obtain_dep ⟨closed, νκ⟩ := js_relative_reflected_hull_closure_l Z source.omega
      nTrans vTrans emb crit hull cf.isCardinal.1 contains closedH
    obtain_dep ⟨_, U₀, aU₀, trace⟩ := (rows a U).mp aU
    exact js_relative_restricted_component_gap_l Z source nTrans vTrans emb crit πμ
      supports slotV derived rud closed νκ agree cf original restricted below aU₀ aU trace
      fn hn ha space γX fX unbounded
  obtain_dep ⟨_, targetSeq⟩ := cf.hasCofinalSequence
  have transY := actual.transitive_l Z codeY.1
  have limitΓ := (Smap_d.limit_l Z source.omega source.transitive transY sourceCode codeY hj image).mp
    targetSeq.isLimitOrdinal
  obtainₛ T, read := ⟪y ∈ Γ | ∃ β ∈ γ, rd_entry0_sat_l(β, y, j)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have member y : M.mem y T ↔ ∃ b, M.mem b γ ∧ Rd_entry_d b y j :=
    (read y).trans ⟨And.right, fun ⟨b, hb, by'⟩ =>
      ⟨(Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega sourceCode codeY hj by' image).mp hb, b, hb, by'⟩⟩
  refine ⟨T, ⟨limitΓ, fun y hy => ((read y).mp hy).1, ?_⟩, member⟩
  intro x
  constructor
  · intro hx
    obtain_dep ⟨b, y, hb, by', xy⟩ := above x hx
    exact ⟨y, (member y).mpr ⟨b, hb, by'⟩, xy⟩
  · rintro ⟨y, hy, xy⟩
    exact limitΓ.1.transitive y ((read y).mp hy).1 x xy

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
