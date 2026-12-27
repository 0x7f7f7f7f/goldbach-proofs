import YesMetaZFC.Model.SetTheory.Relations.BoundedRelativization
import YesMetaZFC.SetTheory.Collapse.Uniqueness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalTruth

/-! # Jensen–Steel 4.12 的遗漏子集回拉

原扩张鼠上的任意有限公式沿同一个完整初等图传到坍塌层。用共同层中的
实际关系图对该公式作有界解释，再分离出原来的序数子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原坍塌层是共同谓词下的真初段时，沿完整初等图回拉原定义。原序数及其所有
    成员被固定，故在共同层中分离得到同一个集合。 -/
theoremₛ js_stack_cutpoint_formula_mem_l
    {ω E w W D b B H U A F j c R d T δ S : M.Domain}
    (hw : M.IsOmega ω) (ow : M.IsOrdinal w) (hW : Ja_value_d E w W)
    (bw : M.mem b w) (hB : Ja_value_d D b B)
    (agree : ∀ x, M.mem x B → (M.mem x D ↔ M.mem x E))
    (iso : Mc_iso_d H B F) (inverse : ∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y F)
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c B D R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d U A T)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d B U j)
    (hull : M.MemberSubset H U) (oδ : M.IsOrdinal δ)
    (δH : M.mem δ H) (covered : M.MemberSubset δ H)
    {n : Nat} {p : Formula 1 (n + 1)} (cp : p.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := T) dst.1.2.1) n)
    (inside : ∀ i, M.mem (η.bound i).val H)
    (read : ∀ x, M.mem x S ↔ ∃ hx : M.mem x δ,
      Formula.satisfies (η.push ⟨x, hull x (covered x hx)⟩) p) :
    M.mem S W := by
  have tB := ja_value_trans_l (ZF.models_kpi_l Z) hB
  have tW := ja_value_trans_l (ZF.models_kpi_l Z) hW
  have bW := ja_value_mem_l (ZF.models_kpi_l Z) bw (ja_value_congr_l (ZF.models_kpi_l Z) (ow.mem bw) hB agree) hW
  have cut : Ra_cut_d E B D := ra_cut_iff_l.mpr fun x =>
    ⟨fun hx => ⟨src.2.1 x hx, (agree x (src.2.1 x hx)).mp hx⟩,
      fun ⟨hx, he⟩ => (agree x hx).mpr he⟩
  have dW := (ja_value_closed_l (ZF.models_kpi_l Z) ow hW).2 B bW D cut
  have rW := ja_rel_mem_l Z ow hW bW dW src
  have fixed {x : M.Domain} (xh : M.mem x H) (xδ : M.MemberSubset x δ) :
      Rd_entry_d x x F ∧ M.mem x B := by
    obtain_dep ⟨y, yb, xy⟩ := iso.function.2.1 x xh
    have eq : x = y := mc_fixed_subset_l (ZF.models_kpi_l Z) oδ.transitive covered xδ
      (iso.toMc_map_d.canonical_l (ZF.models_kpi_l Z) tB xy)
    subst y
    exact ⟨xy, yb⟩
  have δB := (fixed δH (fun _ hx => hx)).2
  have lowEdge x (hx : M.mem x δ) : Rd_entry_d x x j :=
    (inverse x x).mpr (fixed (covered x hx) (oδ.transitive x hx)).1
  have params (i : Fin n) := iso.function.2.1 (η.bound i).val (inside i)
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice params
  obtain ⟨u, hu⟩ := src.1.2.1
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1) n :=
    ⟨fun i => ⟨a i, (ha i).1⟩, fun _ => ⟨u, hu⟩⟩
  have edges i : Rd_entry_d (ρ.bound i).val (η.bound i).val j :=
    (inverse _ _).mpr (ha i).2
  let slots : Fin (n + 1) → Term (n + 3) :=
    Fin.cases .newest (fun i => .bound i.succ.succ.succ)
  let carrier : Term (n + 3) := .bound 1
  let relation : Term (n + 3) := .bound 2
  let q := rr0_rel_m p carrier relation slots
  have cq : q.FreeClosed := rr0_rel_closed_l p cp carrier relation slots rfl rfl
    (Fin.cases rfl (fun _ => rfl))
  let φ : Delta0UnarySchema (n + 2) :=
    { code := closedₛ[cq] q, delta0 := (rr0_rel_delta_l p carrier relation slots).of_open_l cq }
  let σ : Env M (n + 2) :=
    ⟨Fin.cases B (Fin.cases R (fun i => (ρ.bound i).val)), fun _ => B⟩
  have σW : ∀ i, M.mem (σ.bound i) W :=
    Fin.cases bW (Fin.cases rW (fun i => tW B bW (ρ.bound i).val (ρ.bound i).property))
  have sat x (hx : M.mem x δ) : φ.toUnarySchema.denote σ x ↔
      Formula.satisfies (η.push ⟨x, hull x (covered x hx)⟩) p := by
    let θ := ρ.push ⟨x, tB δ δB x hx⟩
    have query : Formula.satisfies (σ.push x) q ↔ Formula.satisfies θ p :=
      (rr0_rel_sat_l (ZF.modelsKP Z) p (σ.push x) carrier relation slots).trans
        (rr_rel_sat_l (kp_pair_l (ZF.modelsKP Z)) src.1.2.1 p cp θ (σ.push x) carrier relation slots rfl rfl
          (Fin.cases rfl (fun _ => rfl)))
    have move := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw src.1 dst.1 map p cp θ
      (η.push ⟨x, hull x (covered x hx)⟩) (Fin.cases (lowEdge x hx) edges)
    exact (UnarySchema.read_open q cq σ x).trans (query.trans move)
  obtain_dep ⟨S', sW, separated⟩ := ja_separation_l Z ow hW (tW B bW δ δB) φ σ σW
  have eq : S = S' := Z.1.eq_of_same_members S S' fun x => by
    rw [read x, separated x]
    exact ⟨fun ⟨hx, hs⟩ => ⟨hx, (sat x hx).mpr hs⟩, fun ⟨hx, hs⟩ => ⟨hx, (sat x hx).mp hs⟩⟩
  exact eq.symm ▸ sW

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
