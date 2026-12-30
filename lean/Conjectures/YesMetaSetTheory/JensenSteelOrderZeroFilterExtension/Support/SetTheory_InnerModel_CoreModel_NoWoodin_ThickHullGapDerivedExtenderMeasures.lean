import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroFilterExtension.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapCollapseCriticalExtender

/-! # 4.31 的实际逆坍塌子集迹与一元派生滤子

本模块只使用父定理给出的实际逆坍塌 `σ : B → W`。壳性质中的原像给出
`σ(A)` 的精确图；固定序数与坍塌成员关系证明 `σ(A) ∩ ν = A`。随后在
`W` 的 `ν` 的幂集上用内部分离构造一元派生滤子，并从实际像的布尔运算
证明其补集判据。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)

/-- 壳性质只给出 `Fc(a)=A`。由此得到 `A∈B` 和实际逆像 `σ(A)=a`，
    并证明 `σ(A)∩ν=A`；不声称 `A∈hull` 或 `σ(A)=A`。 -/
theoremₛ js_thick_hull_inverse_subset_trace_l
    {X hull B Fc j ν A : M.Domain}
    (collapse : Mc_iso_d hull B Fc)
    (entries : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) y x j ↔ Rd_entry_d x y Fc)
    (fixed : ∀ α, M.mem α ν → Rd_entry_d α α j)
    (hullProperty : ∀ A, M.mem A X → M.MemberSubset A ν →
      ∃ a, M.mem a hull ∧ Rd_entry_d a A Fc)
    (hA : M.mem A X) (hsub : M.MemberSubset A ν) :
    ∃ a C, M.mem a hull ∧ Rd_entry_d a A Fc ∧ M.mem A B ∧
      Rd_entry_d A a j ∧
      (∀ x, M.mem x C ↔ M.mem x a ∧ M.mem x ν) ∧ C = A := by
  obtain_dep ⟨a, haH, hFa⟩ := hullProperty A hA hsub
  have hAB : M.mem A B := (collapse.function.bound_l hFa).2
  have hAj : Rd_entry_d A a j := (entries a A).mpr hFa
  have fixedF : ∀ α, M.mem α ν → Rd_entry_d α α Fc := by
    intro α hα
    exact (entries α α).mp (fixed α hα)
  obtainₛ C, readC := ⟪x ∈ a | x ∈ ν⟫ via (ZFC.models_zf_l hZFC)
  have hCA : C = A := by
    apply (ZFC.models_zf_l hZFC).1.eq_of_same_members
    intro x
    rw [readC x]
    constructor
    · rintro ⟨hxa, hxν⟩
      exact (collapse.member x a x A (fixedF x hxν) hFa).mp hxa
    · intro hxA
      have hxν := hsub x hxA
      exact ⟨(collapse.member x a x A (fixedF x hxν) hFa).mpr hxA, hxν⟩
  exact ⟨a, C, haH, hFa, hAB, hAj, readC, hCA⟩

/-- 实际初等映射保持补集。这里传递的是 `ν \ A` 的整像公式，而不是把
    `σ(A)` 点态当成 `A`。 -/
theoremₛ js_thick_hull_smap_difference_l
    {ω c d B X R S j ν A C A' C' ν' : M.Domain}
    (hω : M.IsOmega ω) (transB : M.TransitiveSet B) (transX : M.TransitiveSet X)
    (sourceB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c B R) (targetX : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) d X S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω c d B X j)
    (hC : ∀ x, M.mem x C ↔ M.mem x ν ∧ ¬ M.mem x A)
    (hA' : Rd_entry_d A A' j) (hC' : Rd_entry_d C C' j)
    (hν' : Rd_entry_d ν ν' j) :
    ∀ y, M.mem y C' ↔ M.mem y ν' ∧ ¬ M.mem y A' := by
  let φ : Formula 1 3 := .conj
    (Formula.forallMem (.bound 1)
      (.iff (.mem .newest (.bound 1)) (.neg (.mem .newest (.bound 3)))))
    (Formula.forallMem (.bound 0) (.mem .newest (.bound 2)))
  let ρ (D k E : M.Domain) : Env M 3 :=
    ⟨Fin.cases D (Fin.cases k (Fin.cases E (fun _ => D))), fun _ => D⟩
  have read D k E : Formula.satisfies (ρ D k E) φ ↔
      (∀ y, M.mem y k → (M.mem y D ↔ ¬ M.mem y E)) ∧ M.MemberSubset D k := by
    simp only [φ, Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
      Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, Formula.satisfies_neg_iff]
    rfl
  have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) (ZFC.models_zf_l hZFC) hω transB transX sourceB targetX map φ
    (by dsimp only [φ]; decide)
    (.conj (.forallMem _ (.iff (.mem _ _) (.neg (.mem _ _))))
      (.forallMem _ (.mem _ _))) (ρ C ν A) (ρ C' ν' A')
    (Fin.cases hC' (Fin.cases hν' (Fin.cases hA' (fun i => Fin.elim0 i))))
  have sourceRead : Formula.satisfies (ρ C ν A) φ := (read C ν A).mpr
    ⟨fun y hy => ⟨fun h => ((hC y).mp h).2, fun h => (hC y).mpr ⟨hy, h⟩⟩,
      fun y hy => ((hC y).mp hy).1⟩
  obtain ⟨hit, subset⟩ := (read C' ν' A').mp (transfer.mp sourceRead)
  exact fun y => ⟨fun hy => ⟨subset y hy, (hit y (subset y hy)).mp hy⟩,
    fun hy => (hit y hy.1).mpr hy.2⟩

/-- 在 `P(ν)^W` 上用内部分离构造实际一元派生滤子。对每个支撑
    `a<σ(ν)`，补集判据给出超滤子律；若 `a<ν`，子集迹进一步把测度
    判据化简为 `a∈A`。 -/
theoremₛ js_thick_hull_derived_arity_one_filter_l
    {ω c e X R B S hull Fc j ν a image Pν : M.Domain}
    (hω : M.IsOmega ω) (transB : M.TransitiveSet B) (transX : M.TransitiveSet X)
    (hνX : M.mem ν X)
    (hPν : ∀ A, M.mem A Pν ↔ M.mem A X ∧ M.MemberSubset A ν)
    (complements : ∀ A, M.mem A Pν → ∃ C, M.mem C X ∧
      ∀ x, M.mem x C ↔ M.mem x ν ∧ ¬ M.mem x A)
    (sourceX : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) c X R) (sourceB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) e B S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω e c B X j)
    (collapse : Mc_iso_d hull B Fc)
    (entries : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) y x j ↔ Rd_entry_d x y Fc)
    (fixed : ∀ α, M.mem α ν → Rd_entry_d α α j)
    (hullProperty : ∀ A, M.mem A X → M.MemberSubset A ν →
      ∃ a, M.mem a hull ∧ Rd_entry_d a A Fc)
    (hνj : Rd_entry_d ν image j) (haImage : M.mem a image) :
    ∃ U,
      (∀ A, M.mem A U ↔ M.mem A Pν ∧
        ∃ C, Rd_entry_d A C j ∧ M.mem a C) ∧
      (M.mem a ν → ∀ A, M.mem A Pν → (M.mem A U ↔ M.mem a A)) ∧
      (∀ A, M.mem A Pν → ∃ C, M.mem C Pν ∧
        (∀ x, M.mem x C ↔ M.mem x ν ∧ ¬ M.mem x A) ∧
        (M.mem A U ↔ ¬ M.mem C U)) ∧
      M.mem ν U := by
  obtainₛ U, readU := ⟪A ∈ X | A ∈ Pν ∧
    ∃ C, rd_entry0_sat_l(A, C, j) ∧ a ∈ C⟫ via (ZFC.models_zf_l hZFC)
  have readFilter (A : M.Domain) :
      M.mem A U ↔ M.mem A Pν ∧ ∃ C, Rd_entry_d A C j ∧ M.mem a C := by
    constructor
    · intro hAU
      obtain_dep ⟨_hAX, hAP, htest⟩ := (readU A).mp hAU
      exact ⟨hAP, htest⟩
    · rintro ⟨hAP, htest⟩
      exact (readU A).mpr ⟨((hPν A).mp hAP).1, hAP, htest⟩
  have readImage (D D' : M.Domain) (hDP : M.mem D Pν)
      (hDD' : Rd_entry_d D D' j) : M.mem D U ↔ M.mem a D' := by
    rw [readFilter D]
    constructor
    · rintro ⟨_hDP, E, hDE, haE⟩
      have hE : E = D' := map.1.1.1.2 D E D' hDE hDD'
      exact hE ▸ haE
    · intro haD'
      exact ⟨hDP, D', hDD', haD'⟩
  have inB (D : M.Domain) (hDX : M.mem D X) (hDsub : M.MemberSubset D ν) :
      M.mem D B := by
    obtain_dep ⟨pre, _preH, hFpre⟩ := hullProperty D hDX hDsub
    exact (collapse.function.bound_l hFpre).2
  have measure : M.mem a ν → ∀ A, M.mem A Pν → (M.mem A U ↔ M.mem a A) := by
    intro haν A hAP
    have hAX : M.mem A X := ((hPν A).mp hAP).1
    have hsub : M.MemberSubset A ν := ((hPν A).mp hAP).2
    obtain_dep ⟨pre, cut, _preH, _Fpre, hAB, hσA, readCut, hcut⟩ :=
      js_thick_hull_inverse_subset_trace_l hZFC collapse entries fixed hullProperty hAX hsub
    have hAU := readImage A pre hAP hσA
    have hmem : M.mem a pre ↔ M.mem a A := by
      have h := readCut a
      rw [hcut] at h
      exact ⟨fun hapre => h.mpr ⟨hapre, haν⟩, fun haA => (h.mp haA).1⟩
    exact hAU.trans hmem
  have ultrafilter : ∀ A, M.mem A Pν → ∃ C, M.mem C Pν ∧
      (∀ x, M.mem x C ↔ M.mem x ν ∧ ¬ M.mem x A) ∧
      (M.mem A U ↔ ¬ M.mem C U) := by
    intro A hAP
    have hAX : M.mem A X := ((hPν A).mp hAP).1
    have hsub : M.MemberSubset A ν := ((hPν A).mp hAP).2
    have hAB : M.mem A B := inB A hAX hsub
    obtain_dep ⟨A', _A'B, hA'⟩ := map.1.1.2.2 A hAB
    obtain_dep ⟨C, hCX, readC⟩ := complements A hAP
    have hCsub : M.MemberSubset C ν := fun x hx => ((readC x).mp hx).1
    have hCP : M.mem C Pν := (hPν C).mpr ⟨hCX, hCsub⟩
    have hCB : M.mem C B := inB C hCX hCsub
    obtain_dep ⟨C', _C'B, hC'⟩ := map.1.1.2.2 C hCB
    have hdifference := js_thick_hull_smap_difference_l hZFC hω transB transX sourceB sourceX map
      readC hA' hC' hνj
    have haC' : M.mem a C' ↔ ¬ M.mem a A' := by
      constructor
      · intro haC
        exact ((hdifference a).mp haC).2
      · intro haA
        exact (hdifference a).mpr ⟨haImage, haA⟩
    have hAU : M.mem A U ↔ M.mem a A' := readImage A A' hAP hA'
    have hCU : M.mem C U ↔ M.mem a C' := readImage C C' hCP hC'
    refine ⟨C, hCP, readC, ?_⟩
    constructor
    · intro hAin hCin
      exact (haC'.mp (hCU.mp hCin)) (hAU.mp hAin)
    · intro hnot
      apply hAU.mpr
      apply Classical.byContradiction
      intro haA
      apply hnot
      apply hCU.mpr
      exact haC'.mpr haA
  have hνP : M.mem ν Pν := (hPν ν).mpr ⟨hνX, fun _ h => h⟩
  have hνU : M.mem ν U := (readImage ν image hνP hνj).mpr haImage
  exact ⟨U, readFilter, measure, ultrafilter, hνU⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
