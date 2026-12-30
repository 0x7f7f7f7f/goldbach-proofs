import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_Stacking_RegularCollapseFromHull
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_Stacking_RegularHullChainClosure
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_Premouse_ExtenderDerivedFragment
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFragment

/-! # Stacking 3.4 第一处严格不等式的 hull-certified 证据

在 `E₀` 的实际可数闭壳上，只用原逆坍塌、壳链闭性和序数截取构造证据。
这里不使用 `2^{<Ω} = Ω`，也不要求坍塌目标 `H_ξ` 正则。实际栈高度处的
限制图是完整导出扩张子的片段；因此后续可在扩张子真支持上读回短主图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 从原壳链和同一逆坍塌直接取得源、靶 `ω`-闭性，以及实际折叠栈、
    扩张子和栈高度。该结论不使用目标正则性、幂集界或 GCH。 -/
theoremₛ stacking_regular_chain_inverse_collapse_closure_l
    {ω θ T X γ κ targetStack targetE c R d S family levels stage : M.Domain}
    (hw : M.IsOmega ω) (ordθ : M.IsOrdinal θ) (ordγ : M.IsOrdinal γ)
    (γθ : M.mem γ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T)
    (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T R) (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c d T R X S) (elem : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d)
    (γX : M.mem γ X) (moved : M.mem κ γ) (wκ : M.mem ω κ)
    (cap : ∀ a, M.mem a κ ↔ M.mem a γ ∧ M.mem a X)
    (chain : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) family γ levels)
    (mono : Cc_increasing_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) family) (atStage : Rd_entry_d stage X family)
    (continuous : ∀ i A, Rd_entry_d i A family → M.IsLimitOrdinal i →
      ∀ x, M.mem x A ↔ ∃ j B, M.mem j i ∧ Rd_entry_d j B family ∧ M.mem x B)
    (closedSuccessor : ∀ i j B, M.SuccessorOf j i → Rd_entry_d j B family →
      ∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω B → M.mem g B)
    (index : (∃ i, M.SuccessorOf stage i) ∨
      (∃ ν, M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ν stage ∧ M.mem ω ν))
    (stackX : M.mem targetStack X) (trTargetStack : M.TransitiveSet targetStack)
    (γStack : M.mem γ targetStack) (eX : M.mem targetE X) :
    ∃ P f k p Rp Stack E lam, M.TransitiveSet P ∧ Mc_iso_d X P f ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P Rp ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p c P T k ∧
      (∀ x a, Rd_entry_d a x k ↔ Rd_entry_d x a f) ∧
      Rd_entry_d κ γ k ∧ (∀ a, M.mem a κ → Rd_entry_d a a k) ∧
      (∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω X → M.mem g X) ∧
      (∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω P → M.mem g P) ∧
      Rd_entry_d Stack targetStack k ∧ Rd_entry_d E targetE k ∧
      M.TransitiveSet Stack ∧ M.mem κ Stack ∧
      M.IsOrdinal lam ∧ Ra_height_d lam Stack := by
  have trT := ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hT
  have closedX := stacking_hull_chain_omega_closed_l C ordγ chain mono atStage
    continuous closedSuccessor index
  have ordκ := ordγ.mem moved
  obtain_dep ⟨P, f, k, p, Rp, trP, collapse, _, reverse, src, map⟩ :=
    selem_collapse_l (ZFC.models_zf_l C) hw trT dst sub elem
  have range (x : M.Domain) : M.mem x X ↔ ∃ a, Rd_entry_d a x k := by
    constructor
    · intro hx
      obtain_dep ⟨a, _, xa⟩ := collapse.function.2.1 x hx
      exact ⟨a, (reverse x a).mpr xa⟩
    · rintro ⟨a, ax⟩
      exact (collapse.function.bound_l ((reverse x a).mp ax)).1
  obtain_dep ⟨_, fixed⟩ := mem_embedding_fixed_l (ZFC.models_zf_l C) trP map.1
    (fun _ _ _ _ aa bb => map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst aa bb) ordκ.transitive
    (fun a ha => (range a).mp ((cap a).mp ha).2)
  obtain_dep ⟨b, bP, γb⟩ := collapse.function.2.1 γ γX
  have eqκ : b = κ := by
    apply (ZFC.models_zf_l C).1.eq_of_same_members b κ
    intro a
    constructor
    · intro ab
      obtain_dep ⟨x, xa⟩ := collapse.onto a (trP b bP a ab)
      have xγ := (collapse.member x γ a b xa γb).mpr ab
      have xκ := (cap x).mpr ⟨xγ, (collapse.function.bound_l xa).1⟩
      have same := map.1.2 a x x ((reverse x a).mpr xa) (fixed x xκ)
      exact same.symm ▸ xκ
    · intro aκ
      exact (collapse.member a γ a b ((reverse a a).mp (fixed a aκ)) γb).mp ((cap a).mp aκ).1
  have κγ : Rd_entry_d κ γ k := (reverse γ κ).mpr (eqκ ▸ γb)
  have closedP (g : M.Domain) (gg : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω P) : M.mem g P := by
    obtain_dep ⟨j, jj, _, back⟩ := stacking_kunen_pull_sequence_l (ZFC.models_zf_l C) hw trP trT src dst map
      fixed range (ordκ.transitive ω wκ) gg
    exact map.1.1.input_mem_of_pairMember (back (closedX j jj))
  obtain_dep ⟨Stack, sP, rawS⟩ := collapse.function.2.1 targetStack stackX
  obtain_dep ⟨E, _, rawE⟩ := collapse.function.2.1 targetE eX
  have sEdge := (reverse targetStack Stack).mpr rawS
  have eEdge := (reverse targetE E).mpr rawE
  have stackP : M.MemberSubset Stack P := trP Stack sP
  have κStack : M.mem κ Stack :=
    (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst κγ sEdge).mpr γStack
  have trStack : M.TransitiveSet Stack := by
    intro a ha b hb
    obtain_dep ⟨a', _, aa⟩ := map.1.1.2.2 a (stackP a ha)
    obtain_dep ⟨b', _, bb⟩ := map.1.1.2.2 b (trP a (stackP a ha) b hb)
    have aS := (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst aa sEdge).mp ha
    have ba := (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst bb aa).mp hb
    exact (map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst bb sEdge).mpr (trTargetStack a' aS b' ba)
  obtain_dep ⟨lam, olam, height⟩ := KP.ordinal_part_l (ZF.modelsKP (ZFC.models_zf_l C)) trStack
  exact ⟨P, f, k, p, Rp, Stack, E, lam, trP, collapse, src, map, reverse, κγ, fixed,
    closedX, closedP, sEdge, eEdge, trStack, κStack, olam, height⟩

/-- 在同一被测域 `Stack ∩ 𝒫(κ)` 上，把原逆坍塌逐行截到指定序数。
    这张图是实际函数图，不依赖任何坍塌认证或目标正则性。 -/
theoremₛ stacking_regular_collapse_restriction_graph_l
    {ω P T k κ cutoff Stack D p c : M.Domain}
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p c P T k) (stackP : M.MemberSubset Stack P)
    (d : ∀ x, M.mem x D ↔ M.mem x Stack ∧ M.MemberSubset x κ) :
    ∃ F U, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F D U ∧ M.IsPowerSetOf U cutoff ∧
      ∀ x z, Rd_entry_d x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, Rd_entry_d x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a cutoff := by
  obtainₛ U, u := ⟪𝒫(cutoff)⟫
  obtainₛ F, graph, read := ⟪x ∈ D ↦ z ∈ U | ∃ y ∈ T, Rd_entry_d(x, y, k) ∧
    ∀ t, t ∈ z ↔ t ∈ y ∧ t ∈ cutoff⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  case total =>
    intro x xD
    obtain ⟨xS, sub⟩ := (d x).mp xD
    obtain_dep ⟨y, yT, xy⟩ := map.1.1.2.2 x (stackP x xS)
    obtain_dep ⟨z, iz⟩ := KP.intersection_exists_d (ZF.modelsKP (ZFC.models_zf_l C)) y cutoff
    exact ⟨z, y, yT, xy, iz⟩
  case unique =>
    intro x xD z v hz hv
    obtain ⟨xS, sub⟩ := (d x).mp xD
    obtain_dep ⟨y, yT, xy, iz⟩ := hz
    obtain_dep ⟨w, wT, xw, iv⟩ := hv
    have eq := map.1.1.1.2 x y w xy xw
    subst w
    exact (ZFC.models_zf_l C).1.eq_of_same_members z v fun t => (iz t).trans (iv t).symm
  case bound =>
    intro x z _ hz
    obtain_dep ⟨_, _, _, iz⟩ := hz
    exact (u z).mpr (fun t ht => ((iz t).mp ht).2)
  refine ⟨F, U, graph, u, fun x z => (read x z).trans ?_⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨xD, y, _, xy, iz⟩
    obtain ⟨xS, sub⟩ := (d x).mp xD
    exact ⟨xS, sub, y, xy, iz⟩
  · rintro ⟨xS, sub, y, xy, iz⟩
    exact ⟨(d x).mpr ⟨xS, sub⟩, y, map.1.1.output_mem_of_pairMember xy, xy, iz⟩

/-- 两个实际截取图共享被测域；较短图恰为完整图在 `α` 处的 Jensen 片段。
    这是后续真支持读回所需的限制图，且不要求 `α < γ` 严格成立。 -/
theoremₛ stacking_regular_collapse_restriction_fragment_l
    {ω P T k κ γ α Stack p c : M.Domain}
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p c P T k) (stackP : M.MemberSubset Stack P)
    (oα : M.IsOrdinal α) (sub : M.MemberSubset α γ) :
    ∃ Full F D U V, Fn0_d D V Full ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Full D V ∧
      M.IsPowerSetOf V γ ∧ Fn0_d D U F ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F D U ∧
      M.IsPowerSetOf U α ∧
      (∀ x, M.mem x D ↔ M.mem x Stack ∧ M.MemberSubset x κ) ∧
      Je_fragment_d α Full F ∧
      (∀ x z, Rd_entry_d x z Full ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, Rd_entry_d x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a γ) ∧
      (∀ x z, Rd_entry_d x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, Rd_entry_d x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a α) := by
  obtainₛ D, d := ⟪x ∈ Stack | x ⊆ κ⟫
  obtain_dep ⟨Full, V, fullGraph, fullPow, fullRows⟩ :=
    stacking_regular_collapse_restriction_graph_l C (cutoff := γ) map stackP d
  obtain_dep ⟨F, U, localGraph, localPow, localRows⟩ :=
    stacking_regular_collapse_restriction_graph_l C (cutoff := α) map stackP d
  have frag : Je_fragment_d α Full F := by
    apply Je_fragment_d.of_entries_l (ZFC.models_zf_l C).1 (fun q hq => localGraph.1.1 q hq)
    intro x z
    refine (localRows x z).trans ⟨?_, ?_⟩
    · rintro ⟨xStack, xκ, y, xy, cut⟩
      obtain_dep ⟨w, cutγ⟩ := KP.intersection_exists_d (ZF.modelsKP (ZFC.models_zf_l C)) y γ
      refine ⟨w, (fullRows x w).mpr ⟨xStack, xκ, y, xy, cutγ⟩, ra_cut_iff_l.mpr ?_⟩
      intro a
      rw [cut a, cutγ a]
      exact ⟨fun h => ⟨⟨h.1, sub a h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    · rintro ⟨y, hxy, cut⟩
      obtain_dep ⟨xStack, xκ, w, xw, cutγ⟩ := (fullRows x y).mp hxy
      refine ⟨xStack, xκ, w, xw, ?_⟩
      intro a
      rw [ra_cut_iff_l.mp cut a, cutγ a]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, sub a h.2⟩, h.2⟩⟩
  have fullFn := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l C)) fullGraph
  have localFn := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l C)) localGraph
  exact ⟨Full, F, D, U, V, fullFn, fullGraph, fullPow, localFn, localGraph,
    localPow, d, frag, fullRows, localRows⟩

/-- 用于 Definition 4.17 的闭壳坍塌与一元图。坍塌源和逆坍塌像均 `ω`-闭，
    实际栈段在源壳中，且真支持上的限制图是完整导出扩张子的片段。 -/
noncomputable def Stacking_hull_collapse_fragment_d
    (ω κ γ lam Stack E Full F : M.Domain) : Prop :=
  ∃ P T X f k p c R S D U V,
    M.TransitiveSet P ∧ Mc_iso_d X P f ∧
    (∀ x a, Rd_entry_d a x k ↔ Rd_entry_d x a f) ∧
    Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P R ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T S ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p c P T k ∧
    (∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω P → M.mem g P) ∧
    (∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω X → M.mem g X) ∧
    M.mem Stack P ∧ M.mem E P ∧ M.TransitiveSet Stack ∧ M.mem κ Stack ∧
    Rd_entry_d κ γ k ∧ (∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ k) ∧
    M.IsOrdinal lam ∧ Ra_height_d lam Stack ∧ M.mem κ lam ∧
    (lam = γ ∨ M.mem lam γ) ∧
    Fn0_d D V Full ∧ Fn0_d D U F ∧
    M.IsPowerSetOf V γ ∧ M.IsPowerSetOf U lam ∧
    (∀ x, M.mem x D ↔ M.mem x Stack ∧ M.MemberSubset x κ) ∧
    Je_fragment_d lam Full F ∧
    (∀ x z, Rd_entry_d x z Full ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a γ) ∧
    (∀ x z, Rd_entry_d x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a lam)

/-- 把闭壳数据与实际栈高度处的限制图装配成同一个坍塌片段。
    `above` 和 `length` 只描述内部后继段的归属与上界，不假定栈高严格较小。 -/
theoremₛ stacking_regular_hull_cert_of_closure_l
    {ω T X γ κ lam targetStack targetE c R S P f k p Stack E : M.Domain}
    (ordγ : M.IsOrdinal γ)
    (trP : M.TransitiveSet P) (collapse : Mc_iso_d X P f)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p c P T k)
    (reverse : ∀ x a, Rd_entry_d a x k ↔ Rd_entry_d x a f)
    (κγ : Rd_entry_d κ γ k) (fixed : ∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ k)
    (closedP : ∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω P → M.mem g P)
    (closedX : ∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω X → M.mem g X)
    (stackEdge : Rd_entry_d Stack targetStack k) (eEdge : Rd_entry_d E targetE k)
    (trStack : M.TransitiveSet Stack) (κStack : M.mem κ Stack)
    (olam : M.IsOrdinal lam) (height : Ra_height_d lam Stack)
    (above : M.mem κ lam) (length : lam = γ ∨ M.mem lam γ) :
    ∃ Full F, Stacking_hull_collapse_fragment_d C ω κ γ lam Stack E Full F := by
  have sub : M.MemberSubset lam γ := length.elim
    (fun eq => eq ▸ fun _ h => h)
    (fun lt => ordγ.transitive lam lt)
  have stackP : M.MemberSubset Stack P :=
    trP Stack (map.1.1.input_mem_of_pairMember stackEdge)
  obtain_dep ⟨Full, F, D, U, V, fullFn, _, fullPow, localFn, _, localPow,
    domain, frag, fullRows, localRows⟩ :=
    stacking_regular_collapse_restriction_fragment_l C map stackP olam sub
  refine ⟨Full, F, P, T, X, f, k, p, c, R, S, D, U, V, ?_⟩
  exact ⟨trP, collapse, reverse, src, dst, map, closedP, closedX,
    map.1.1.input_mem_of_pairMember stackEdge,
    map.1.1.input_mem_of_pairMember eEdge, trStack, κStack, κγ, fixed,
    olam, height, above, length, fullFn, localFn, fullPow, localPow,
    domain, frag, fullRows, localRows⟩

/-- `E₀` 链行的统一入口：先取得源、靶 `ω`-闭壳和实际栈高度；在实际高度
    具有内部后继段归属与上界时，直接产出该坍塌片段。 -/
theoremₛ stacking_regular_chain_hull_cert_l
    {ω θ T X γ κ targetStack targetE c R d S family levels stage : M.Domain}
    (hw : M.IsOmega ω) (ordθ : M.IsOrdinal θ) (ordγ : M.IsOrdinal γ)
    (γθ : M.mem γ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T)
    (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T R) (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c d T R X S) (elem : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω c d)
    (γX : M.mem γ X) (moved : M.mem κ γ) (wκ : M.mem ω κ)
    (cap : ∀ a, M.mem a κ ↔ M.mem a γ ∧ M.mem a X)
    (chain : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) family γ levels)
    (mono : Cc_increasing_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) family) (atStage : Rd_entry_d stage X family)
    (continuous : ∀ i A, Rd_entry_d i A family → M.IsLimitOrdinal i →
      ∀ x, M.mem x A ↔ ∃ j B, M.mem j i ∧ Rd_entry_d j B family ∧ M.mem x B)
    (closedSuccessor : ∀ i j B, M.SuccessorOf j i → Rd_entry_d j B family →
      ∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω B → M.mem g B)
    (index : (∃ i, M.SuccessorOf stage i) ∨
      (∃ ν, M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ν stage ∧ M.mem ω ν))
    (stackX : M.mem targetStack X) (trTargetStack : M.TransitiveSet targetStack)
    (γStack : M.mem γ targetStack) (eX : M.mem targetE X) :
    ∃ P f k p Rp Stack E lam, M.TransitiveSet P ∧ Mc_iso_d X P f ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P Rp ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p c P T k ∧
      (∀ x a, Rd_entry_d a x k ↔ Rd_entry_d x a f) ∧
      Rd_entry_d κ γ k ∧ (∀ a, M.mem a κ → Rd_entry_d a a k) ∧
      (∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω X → M.mem g X) ∧
      (∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω P → M.mem g P) ∧
      Rd_entry_d Stack targetStack k ∧ Rd_entry_d E targetE k ∧
      M.TransitiveSet Stack ∧ M.mem κ Stack ∧
      M.IsOrdinal lam ∧ Ra_height_d lam Stack ∧
      (M.mem κ lam → (lam = γ ∨ M.mem lam γ) →
        ∃ Full F, Stacking_hull_collapse_fragment_d C ω κ γ lam Stack E Full F) := by
  obtain_dep ⟨P, f, k, p, Rp, Stack, E, lam, trP, collapse, src, map, reverse,
    κγ, fixed, closedX, closedP, stackEdge, eEdge, trStack, κStack, olam, height⟩ :=
    stacking_regular_chain_inverse_collapse_closure_l C hw ordθ ordγ γθ hT dst sub elem
      γX moved wκ cap chain mono atStage continuous closedSuccessor index
      stackX trTargetStack γStack eX
  refine ⟨P, f, k, p, Rp, Stack, E, lam, trP, collapse, src, map, reverse, κγ, fixed,
    closedX, closedP, stackEdge, eEdge, trStack, κStack, olam, height, ?_⟩
  intro above length
  exact stacking_regular_hull_cert_of_closure_l C ordγ trP collapse src dst map reverse
    κγ fixed closedP closedX stackEdge eEdge trStack κStack olam height above length

/-- 坍塌片段的实际消费者：在导出扩张子的真支持上，把实际片段
    读回为同一短主图的限制。 -/
theoremₛ stacking_regular_hull_cert_true_support_l
    {ω κ γ lam Stack E Full F : M.Domain}
    (cert : Stacking_hull_collapse_fragment_d C ω κ γ lam Stack E Full F)
    {c₀ S A R d₁ V B T e₂ U C W q j p : M.Domain}
    (kp : M.Models KP)
    (src : Spred_d (kp_pair_l kp) c₀ S A R)
    (short : Spred_d (kp_pair_l kp) d₁ V B T)
    (full : Spred_d (kp_pair_l kp) e₂ U C W)
    (shortMap : Spred_s0map_d (kp_pair_l kp) c₀ R d₁ T q src.1 short.1)
    (factor : Spred_s0map_d (kp_pair_l kp) d₁ T e₂ W j short.1 full.1)
    (stackInSource : M.MemberSubset Stack S)
    (ts : M.TransitiveSet S) (tv : M.TransitiveSet V)
    (kLam : Rd_entry_d κ lam q)
    (fixedFactor : ∀ x, M.mem x lam → Rd_entry_d x x j)
    (derived : ∀ {x y}, Rd_entry_d x y Full → Rd_entry_d x y p)
    (commute : ∀ {x g y}, Rd_entry_d x g q → Rd_entry_d x y p → Rd_entry_d g y j) :
    ∃ D, (∀ x, M.mem x D ↔ M.mem x Stack ∧ M.MemberSubset x κ) ∧
      ∀ x z, Rd_entry_d x z F ↔ M.mem x D ∧ Rd_entry_d x z q := by
  obtain_dep ⟨P, T₀, X, f, k, p₀, c, R₀, S₀, D, U₀, V₀, trP, collapse, reverse,
    src₀, dst₀, map, closedP, closedX, stackMem, eMem, trStack, κStack, κγ, fixed,
    olam, height, above, length, fullFn, localFn, fullPow, localPow, domain, frag,
    fullRows, localRows⟩ := cert
  refine ⟨D, domain, ?_⟩
  exact je_fragment_short_map_l kp src short full shortMap factor ts tv kLam fixedFactor
    fullFn (fun x xD => ⟨stackInSource x ((domain x).mp xD).1, ((domain x).mp xD).2⟩)
    derived commute frag

end YesMetaZFC.SetTheory.InnerModel.Stacking
