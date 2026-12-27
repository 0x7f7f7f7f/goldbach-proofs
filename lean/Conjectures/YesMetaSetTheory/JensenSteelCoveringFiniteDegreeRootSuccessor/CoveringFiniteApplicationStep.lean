import Conjectures.YesMetaSetTheory.JensenSteelCoveringFiniteApplicationDegree.CoveringProjectumCardinalReturn
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxPostLimitSuccessor.SpecialPhalanxRootRows

/-! # 有限施加度数与早根后继

Jensen–Steel 5.9–5.10。原型的相邻投射决定原临界点处的有限施加度数。
在给定实际活动超幂的早根步骤中，把这个度数写入同一次后继的原表；
读取新行时仍保留原型、施加源、载荷与映射。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theoremₛ js_cover_application_degree_unique_l {ω F ν κ n m : M.Domain}
    (hw : M.IsOmega ω) (left : Js_cover_largest_degree_d ω F ν κ n)
    (right : Js_cover_largest_degree_d ω F ν κ m) : n = m := by
  rcases left with ⟨eq, large⟩ | ⟨notOmega, _, p, _, nw, _, _, row, _, large, _, maximal⟩
  · rcases right with ⟨other, _⟩ | ⟨no, _⟩
    · exact eq.trans other.symm
    · exact (no large).elim
  · rcases right with ⟨_, high⟩ | ⟨_, _, p', _, mw, _, _, row', _, high, _, maximal'⟩
    · exact (notOmega high).elim
    · have ow := hw.isOrdinal (ZF.modelsKP Z)
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ow.mem nw) (ow.mem mw) with eq | nm | mn
      · exact eq
      · exact (maximal m p' nm row' high).elim
      · exact (maximal' n p mn row large).elim

/-- 由原型的实际投射列计算 κ 处的有限度数，连同同一活动超幂的载荷和
    常值映射写入早根后继。新后继度数行的值恰是同一投射列许可的最大度数。 -/
theoremₛ Js_phalanx_tables_d.cover_finite_root_successor_l
    {ω κ c W R lam E μ τ V A a X F ν
      lastRoot s i T Q G E₀ Applied Degrees Nu Lambda D β ownerCode rootCode rootRel
      b Y S j p ell F₀ : M.Domain}
    (tree : Js_phalanx_tables_d Z lastRoot s T Q G E₀ Applied Degrees Nu Lambda D)
    (tip : M.SuccessorOf s i) (root : M.mem β lastRoot)
    (ownerRow : Rd_entry_d i ownerCode Q) (rootRow : Rd_entry_d β rootCode Q)
    (prototype : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode X rootRel) (target : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b Y S)
    (payload : It_payload_d p κ ell F₀) (active : It_active_d Z ω ownerCode rootCode b j p)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ c W R)
    (next : Js_internal_cardinal_successor_d Z W κ lam)
    (oμ : M.IsOrdinal μ) (reflected : Ja_value_d E μ W) (acc : Ra_acceptable_d (ZF.modelsKP Z) E μ)
    (τμ : M.mem τ μ) (reflectedLow : Ja_value_d E τ V) (prototypeLow : Ja_value_d A τ V)
    (sharedHeight : Ra_height_d lam V) (indexBound : M.MemberSubset τ a)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a X) (prototypeAcc : Ra_acceptable_d (ZF.modelsKP Z) A a)
    (finite : Js_cover_finite_projecta_d Z ω A a X F)
    (lowest : Js_cover_omega_projectum_d ω F ν) (low : M.mem ν lam)
    (masterClosed : ∀ {m n ρ b₀ d₀ Y₀ u b' Y' P e S'}, M.SuccessorOf n m →
      (∃ x, M.mem x m) → Rd_entry_d n ρ F → Ra_r1_d (ZF.modelsKP Z) ω A b₀ d₀ Y₀ ρ u b' Y' P e S' →
      Ra_closed_d P Y') :
    ∃ n v T' Q' G' E' Applied' Degrees',
      Js_cover_finite_application_d Z ω A X F ν κ lam τ V n ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode X rootRel ∧
      It_order_d v T' ∧ It_extension_d s i β T Q G E₀ v T' Q' G' E' ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Applied' ∧ M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) Degrees' v ∧
      (∀ x q, Rd_entry_d x q Applied' ↔ Rd_entry_d x q Applied ∨ x = s ∧ q = rootCode) ∧
      (∀ x k, Rd_entry_d x k Degrees' ↔ Rd_entry_d x k Degrees ∨ x = s ∧ k = n) ∧
      (∀ k, Rd_entry_d s k Degrees' ↔ Js_cover_largest_degree_d ω F ν κ k) ∧
      It_map_d G' β s j ∧ It_step_d Z ω T' Q' G' E' i s ∧
      Js_phalanx_applied_step_d T' Q' E' Applied' Degrees' D i s β ownerCode rootCode rootCode b
        p κ ell F₀ n := by
  obtain_dep ⟨n, application⟩ := Js_cover_finite_projecta_d.reflected_application_degree_l Z
    source next oμ reflected acc τμ reflectedLow prototypeLow sharedHeight indexBound oa level
    prototypeAcc finite lowest low masterClosed
  obtain_dep ⟨v, T', Q', G', E', Applied', Degrees', _, order, extension, _, _, _, applies, degrees,
    _, readG, _, readA, readK, _, _, _, step, row⟩ :=
    tree.root_successor_rows_l Z (degree := n) source.omega tip root ownerRow rootRow target payload active
  have atSuccessor k : Rd_entry_d s k Degrees' ↔ Js_cover_largest_degree_d ω F ν κ k := by
    constructor
    · intro key
      rcases (readK s k).mp key with old | added
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) s ((tree.degree_domain s).mpr ⟨k, old⟩)).elim
      · exact added.2.symm ▸ application.degree
    · intro permitted
      have eq := js_cover_application_degree_unique_l Z source.omega permitted application.degree
      exact (readK s k).mpr (Or.inr ⟨rfl, eq⟩)
  have map := (readG β s j).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
  exact ⟨n, v, T', Q', G', E', Applied', Degrees', application, prototype, order, extension, applies,
    degrees, readA, readK, atSuccessor, map, step, row⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
