import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGap

/-! # 厚壳递增遗漏序列的极限步

取原强厚种子族的精确交。给定较早壳的最小遗漏点，索引极限性提供
一个遗漏点严格更大的旧壳。新壳包含在这个见证壳中，因此仍遗漏较早点。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在非零短极限处，强厚交的壳遗漏所有旧最小遗漏点，其新最小遗漏点严格超过
每一个旧点。各阶段的种子、壳与遗漏点由三张同域的原序列表读取。 -/
theoremₛ js_thick_hull_limit_gap_l
    {ω Ω δ κ τ X allowed T D K Q g length seedFamily hullFamily gapFamily G H B : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) τ)
    (ωκ : M.mem ω κ) (τκ : M.mem τ κ) (lengthκ : M.mem length κ)
    (limit : M.IsLimitOrdinal length) (δX : M.MemberSubset δ X)
    (hΩ : M.IsOrdinal Ω) (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (seeds : Fn0_d length seedFamily G) (hulls : Fn0_d length hullFamily H)
    (gaps : Fn0_d length gapFamily B)
    (strong : ∀ i A, Rd_entry_d i A G → Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) δ τ allowed A)
    (oldHulls : ∀ i A J, Rd_entry_d i A G → Rd_entry_d i J H → Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K A J)
    (firstGaps : ∀ i J b, Rd_entry_d i J H → Rd_entry_d i b B →
      M.mem b Ω ∧ M.mem b J ∧ ¬ M.mem b Q ∧
      ∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q → (x = b ∨ M.mem b x))
    (increasing : ∀ i j b c, M.mem i j → Rd_entry_d i b B → Rd_entry_d j c B → M.mem b c)
    (cofinal : ∀ A J, Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) δ τ allowed A → Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K A J →
      ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y J) ∧ M.mem x y) :
    ∃ A J c, Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) δ τ allowed A ∧
      (∀ x, M.mem x A ↔ M.mem x δ ∧ ∀ i C, Rd_entry_d i C G → M.mem x C) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K A J ∧ (∀ i V, Rd_entry_d i V H → M.MemberSubset J V) ∧
      M.mem c Ω ∧ M.mem c J ∧ ¬ M.mem c Q ∧
      (∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q → (x = c ∨ M.mem c x)) ∧
      ∀ i b, Rd_entry_d i b B → ¬ M.mem b J ∧ M.mem b c := by
  obtain_dep ⟨A, hA, read⟩ := js_strong_thick_intersection_l (kp_pair_l (ZF.modelsKP Z)) Z hω hcf regular ωκ τκ lengthκ
    seeds limit.2.1 strong
  have AX : M.MemberSubset A X := fun x hx => δX x ((read x).mp hx).1
  obtain_dep ⟨_, _, J, _, _, _, _, _, hull⟩ := ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z hω (T := T) graph AX
  have subset i V (iV : Rd_entry_d i V H) : M.MemberSubset J V := by
    obtain_dep ⟨C, _, iC⟩ := seeds.2.1 i (hulls.bound_l iV).1
    have hV := oldHulls i C V iC iV
    exact hull.2.2.2 V (fun x hx => hV.1 x (((read x).mp hx).2 i C iC)) hV.2.2.1
  obtain_dep ⟨c, cΩ, cJ, cOutside, first⟩ :=
    js_thick_hull_least_gap_l Z hΩ gΩ bounded (cofinal A J hA hull)
  refine ⟨A, J, c, hA, read, hull, subset, cΩ, cJ, cOutside, first, ?_⟩
  intro i b ib
  obtain_dep ⟨V, _, iV⟩ := hulls.2.1 i (gaps.bound_l ib).1
  obtain_dep ⟨bΩ, _, bOutside, _⟩ := firstGaps i V b iV ib
  obtain_dep ⟨j, jLength, ij⟩ := limit.2.2 i (gaps.bound_l ib).1
  obtain_dep ⟨W, _, jW⟩ := hulls.2.1 j jLength
  obtain_dep ⟨d, _, jd⟩ := gaps.2.1 j jLength
  have bd := increasing i j b d ij ib jd
  have omitted : ¬ M.mem b J := by
    intro hb
    obtain_dep ⟨_, _, _, firstD⟩ := firstGaps j W d jW jd
    rcases firstD b bΩ (subset j W jW b hb) bOutside with same | db
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) d (same ▸ bd)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) b ((hΩ.mem bΩ).transitive d db b bd)
  rcases (firstGaps i V b iV ib).2.2.2 c cΩ (subset i V iV c cJ) cOutside with eq | bc
  · exact (omitted (eq ▸ cJ)).elim
  · exact ⟨omitted, bc⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
